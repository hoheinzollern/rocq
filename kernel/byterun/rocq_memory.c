/***********************************************************************/
/*                                                                     */
/*                          Rocq Compiler                              */
/*                                                                     */
/*        Benjamin Gregoire, projets Logical and Cristal               */
/*                        INRIA Rocquencourt                           */
/*                                                                     */
/*                                                                     */
/***********************************************************************/

#include <stdio.h>
#include <string.h>
#include <stdlib.h>
#include <pthread.h>

#define CAML_INTERNALS
#include <caml/alloc.h>
#include <caml/address_class.h>
#include <caml/roots.h>
#include <caml/version.h>
#include <caml/domain_state.h>

#if OCAML_VERSION >= 50000
#include <caml/shared_heap.h>
#endif

#include "rocq_instruct.h"
#include "rocq_fix_code.h"
#include "rocq_memory.h"
#include "rocq_interp.h"

/* stack (per thread) */

ROCQ_TLS value * rocq_stack_low = NULL;
ROCQ_TLS value * rocq_stack_high = NULL;
ROCQ_TLS value * rocq_stack_threshold = NULL;
asize_t rocq_max_stack_size = Rocq_max_stack_size;

/* interp state (per thread) */

long rocq_saved_sp_offset;
ROCQ_TLS value * rocq_sp = NULL;

/* Registry of live VM stacks, for the GC scan hook. Entries store the
   addresses of the owning thread's TLS variables: thread-local storage has
   stable addresses for the lifetime of the thread, and the hook only runs
   while mutators are stopped (minor GC and root scans are stop-the-world),
   so cross-thread reads here are quiescent. */
typedef struct rocq_vm_stack_entry {
  value ** low;
  value ** high;
  value ** sp;
#if OCAML_VERSION >= 50000
  caml_domain_state * domain;
#endif
  struct rocq_vm_stack_entry * prev, * next;
} rocq_vm_stack_entry;

static rocq_vm_stack_entry * rocq_vm_entries = NULL;
static pthread_mutex_t rocq_vm_entries_mutex = PTHREAD_MUTEX_INITIALIZER;
static pthread_key_t rocq_vm_key;
static ROCQ_TLS rocq_vm_stack_entry * rocq_vm_tls_entry = NULL;

void rocq_vm_ensure_stack(void)
{
  rocq_vm_stack_entry * e;
  if (rocq_stack_low != NULL) return;
  rocq_stack_low = (value *) rocq_stat_alloc(Rocq_stack_size);
  rocq_stack_high = rocq_stack_low + Rocq_stack_size / sizeof (value);
  rocq_stack_threshold = rocq_stack_low + Rocq_stack_threshold / sizeof(value);
  rocq_sp = rocq_stack_high;
  e = (rocq_vm_stack_entry *) malloc(sizeof(rocq_vm_stack_entry));
  if (e == NULL) caml_fatal_error("rocq_vm_ensure_stack: out of memory");
  e->low = &rocq_stack_low;
  e->high = &rocq_stack_high;
  e->sp = &rocq_sp;
#if OCAML_VERSION >= 50000
  e->domain = Caml_state;
#endif
  pthread_mutex_lock(&rocq_vm_entries_mutex);
  e->prev = NULL;
  e->next = rocq_vm_entries;
  if (rocq_vm_entries != NULL) rocq_vm_entries->prev = e;
  rocq_vm_entries = e;
  pthread_mutex_unlock(&rocq_vm_entries_mutex);
  rocq_vm_tls_entry = e;
  pthread_setspecific(rocq_vm_key, e);
}

/* Runs either explicitly (rocq_release_vm_stack, on the owning thread) or as
   the pthread key destructor at thread exit. */
static void rocq_vm_destroy_entry(void * arg)
{
  rocq_vm_stack_entry * e = (rocq_vm_stack_entry *) arg;
  if (e == NULL) return;
  pthread_mutex_lock(&rocq_vm_entries_mutex);
  if (e->prev != NULL) e->prev->next = e->next; else rocq_vm_entries = e->next;
  if (e->next != NULL) e->next->prev = e->prev;
  pthread_mutex_unlock(&rocq_vm_entries_mutex);
  rocq_stat_free(*(e->low));
  free(e);
}

value rocq_release_vm_stack(value unit) /* ML */
{
  if (rocq_vm_tls_entry != NULL) {
    pthread_setspecific(rocq_vm_key, NULL);
    rocq_vm_destroy_entry(rocq_vm_tls_entry);
    rocq_vm_tls_entry = NULL;
    rocq_stack_low = rocq_stack_high = rocq_stack_threshold = rocq_sp = NULL;
  }
  return Val_unit;
}

/* functions over global environment */

void rocq_stat_free (void * blk)
{
  free (blk);
}

value rocq_static_alloc(value size) /* ML */
{
  return (value) rocq_stat_alloc((asize_t) Long_val(size));
}

/* The hook scans every registered stack belonging to [state]'s domain, not
   just the calling thread's: with systhreads, a thread parked mid-interpreter
   still has live values on its VM stack. No mutex here: the hook only runs
   while all mutators of the domain are stopped, and no thread can be parked
   inside the registry critical sections (they contain no OCaml safepoint). */
#if OCAML_VERSION < 50000
static void (*rocq_prev_scan_roots_hook) (scanning_action);

static void rocq_scan_roots(scanning_action action)
{
  register value * i;
  rocq_vm_stack_entry * e;
  for (e = rocq_vm_entries; e != NULL; e = e->next) {
    for (i = *(e->sp); i < *(e->high); i++) {
      if (!Is_block(*i)) continue;
      (*action) (*i, i);
    };
  };
  /* Hook */
  if (rocq_prev_scan_roots_hook != NULL) (*rocq_prev_scan_roots_hook)(action);
}
#else
static void (*rocq_prev_scan_roots_hook) (scanning_action, scanning_action_flags, void *, caml_domain_state *);

static void rocq_scan_roots(scanning_action action, scanning_action_flags flags, void *ctx, caml_domain_state *state)
{
  register value * i;
  rocq_vm_stack_entry * e;
  for (e = rocq_vm_entries; e != NULL; e = e->next) {
    if (e->domain != state) continue;
    for (i = *(e->sp); i < *(e->high); i++) {
      if (!Is_block(*i)) continue;
      (*action) (ctx, *i, i);
    };
  };
  /* Hook */
  if (rocq_prev_scan_roots_hook != NULL) (*rocq_prev_scan_roots_hook)(action, flags, ctx, state);
}
#endif

static int rocq_vm_initialized = 0;

value init_rocq_vm(value unit) /* ML */
{
  if (rocq_vm_initialized) {
    fprintf(stderr, "already open\n");
    fflush(stderr);
    return Val_unit;
  }

  /* Set up the per-thread stack machinery and this thread's stack */
  if (pthread_key_create(&rocq_vm_key, rocq_vm_destroy_entry) != 0)
    caml_fatal_error("init_rocq_vm: pthread_key_create failed");
  rocq_vm_ensure_stack();
  rocq_max_stack_size = Rocq_max_stack_size;

  /* Initialize the interpreter */
  rocq_interprete(NULL, Val_unit, Atom(0), Atom(0), Val_unit, 0);

  /* Initialize GC */
  if (rocq_prev_scan_roots_hook == NULL)
    rocq_prev_scan_roots_hook = caml_scan_roots_hook;
  caml_scan_roots_hook = rocq_scan_roots;
  rocq_vm_initialized = 1;

  return Val_unit;;
}

/* [required_space] is a size in words */
void realloc_rocq_stack(asize_t required_space)
{
  asize_t size;
  value * new_low, * new_high, * new_sp;
  size = rocq_stack_high - rocq_stack_low;
  do {
    size *= 2;
  } while (size < rocq_stack_high - rocq_sp + required_space);
  new_low = (value *) rocq_stat_alloc(size * sizeof(value));
  new_high = new_low + size;

#define shift(ptr) \
    ((char *) new_high - ((char *) rocq_stack_high - (char *) (ptr)))

  new_sp = (value *) shift(rocq_sp);
  memmove((char *) new_sp,
        (char *) rocq_sp,
        (rocq_stack_high - rocq_sp) * sizeof(value));
  rocq_stat_free(rocq_stack_low);
  rocq_stack_low = new_low;
  rocq_stack_high = new_high;
  rocq_stack_threshold = rocq_stack_low + Rocq_stack_threshold / sizeof(value);
  rocq_sp = new_sp;
#undef shift
}
