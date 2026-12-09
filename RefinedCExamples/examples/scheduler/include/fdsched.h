#pragma once
/* Adapted from upstream's examples/scheduler/include/fdsched.h (RefinedC 2e89846b, BSD: docs/licenses/RefinedC-BSD.txt): the annotations are in Lean syntax, and the contracts are restated over a model of packet arrivals where upstream's rest on four axioms; the C is unchanged. RefinedCExamples/README.md says what the proofs are. */
#include "sys/system.h"
#include "fdsched/scheduler.h"

#define MAX_INPUT_CHANNELS 16

//@rc::import fdsched_extra from RefinedCExamples.examples.scheduler.src.fdsched

/* state of the non-preemptive fixed-priority scheduler */
struct
[[rc::parameters("arrivals : PacketArrivals")]]
       [[rc::refined_by("fd_scheduler : fd_sched")]]
[[rc::typedef("fd_t : ...")]]
fd_scheduler {
  /* the file descriptors we monitor */
    [[rc::field("array_p<i32,{fd_scheduler.input_channels at_type (int i32)},{16}>")]]
  int input_channels[MAX_INPUT_CHANNELS];
  [[rc::field("{fd_scheduler.input_channels.length} @ int<u64>")]]
  nfds_t num_channels;

  /* the NP-FP scheduler */
  [[rc::field("{fd_scheduler.sched_state} @ npfp_t<arrivals>")]]
  struct npfp_scheduler sched;
};

void fds_init(struct fd_scheduler* fds);
int fds_add_channel(struct fd_scheduler* fds, int fd);
void fds_set_callback(struct fd_scheduler* fds,
                     message_type_t type, callback_fn_t f, priority_t prio);
int fds_run(struct fd_scheduler* fds);
