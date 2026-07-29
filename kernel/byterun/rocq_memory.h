/***********************************************************************/
/*                                                                     */
/*                          Rocq Compiler                              */
/*                                                                     */
/*        Benjamin Gregoire, projets Logical and Cristal               */
/*                        INRIA Rocquencourt                           */
/*                                                                     */
/*                                                                     */
/***********************************************************************/

#ifndef _ROCQ_MEMORY_
#define _ROCQ_MEMORY_

#include <caml/config.h>
#include <caml/fail.h>
#include <caml/misc.h>
#include <caml/memory.h>
#include <caml/mlvalues.h>


#define Rocq_stack_size (4096 * sizeof(value))
#define Rocq_stack_threshold (256 * sizeof(value))  /* see kernel/cbytegen.ml */
#define Rocq_max_stack_size (256 * 1024)

#define TRANSP 0
#define BOXED 1

/* Execution state is thread-local: OCaml domains (and systhreads) each get
   their own VM stack, lazily allocated on first use. The GC scan hook walks a
   registry of live stacks (see rocq_memory.c), so values on a parked thread's
   stack stay rooted. */
#define ROCQ_TLS _Thread_local

/* stack */

extern ROCQ_TLS value * rocq_stack_low;
extern ROCQ_TLS value * rocq_stack_high;
extern ROCQ_TLS value * rocq_stack_threshold;

/* global_data */

extern int rocq_all_transp;

/* interp state */

extern ROCQ_TLS value * rocq_sp;

/* functions over global environment */

value rocq_static_alloc(value size);  /* ML */

value init_rocq_vm(value unit); /* ML */

/* Allocate and register this thread's VM stack if it does not exist yet.
   Must be called before any access to rocq_sp / the stack bounds. */
void rocq_vm_ensure_stack(void);

/* Free and unregister this thread's VM stack (also runs automatically at
   thread exit). The stack must be inactive, i.e. rocq_sp = rocq_stack_high. */
value rocq_release_vm_stack(value unit); /* ML */

void  realloc_rocq_stack(asize_t required_space);

#endif /* _ROCQ_MEMORY_ */
