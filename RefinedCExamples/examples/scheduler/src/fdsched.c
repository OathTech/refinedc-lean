#include <assert.h>
#include <errno.h>
#include <stddef.h>
/* Adapted from upstream's examples/scheduler/src/fdsched.c (RefinedC 2e89846b, BSD: docs/licenses/RefinedC-BSD.txt): the annotations are in Lean syntax, and the contracts are restated over a model of packet arrivals where upstream's rest on four axioms, with changed loop invariants and proof hints; the C is unchanged apart from the path of the refinedc_malloc.h include. RefinedCExamples/README.md says what the proofs are. */
#include "sys/system.h"
#include "fdsched.h"

#include "fcntl_specs.h"
#include "../include/read_specs.h"
#include <refinedc_malloc.h>

//@rc::import fdsched_extra from RefinedCExamples.examples.scheduler.src.fdsched
//@rc::import fdsched_proof from RefinedCExamples.examples.scheduler.src.fdsched (for proofs only)
//@rc::import GroundBounds from RefinedC.LeanSupport (for proofs only)
[[rc::context("arrivals : PacketArrivals")]]
[[rc::parameters("msg : message_data", "_q : loc")]]
[[rc::args("&own<msg @ message<arrivals, uninit<void*>>>")]]
[[rc::returns("int<i32>")]]
static
int nop_callback(struct message* _) {
  return 0;
}

[[rc::context("arrivals : PacketArrivals")]]
[[rc::instantiate("arrivals := arrivals")]]
[[rc::parameters("_fds_refn : fd_sched", "p : loc")]]
[[rc::args(
    "p @ &own<struct<struct_fd_scheduler,uninit<{mk_array_layout i32 16}>,uninit<u64>,"
    "uninit<struct_npfp_scheduler>>>")]]
[[rc::ensures("own p: {(⟨[], initialize_scheduler⟩ : fd_sched)} @ fd_t<arrivals>")]]
[[rc::tactics("all_goals simp only [initialized_fifos, byte_table_size_eq, num_priorities, num_msg_types, byte_count_eq] at *")]]
[[rc::tactics("all_goals first | omega | exact initial_callbacks_at _ _ | (solve | simp only [initial_callbacks_at]; decide) "
              "| (simp only [initial_queues, initial_callbacks, List.map_replicate]; "
              "first | apply uniform_prefix_step <;> omega | apply uniform_prefix_done; omega)")]]

void fds_init(struct fd_scheduler* fds) {
  fds->num_channels = 0;
  // TODO: RefinedC currently does not accept the following:
  /* fds->sched.prio_levels = (prio_bitmap_t) { 0 }; */
  prio_level_init(&fds->sched.prio_levels);

  // TODO: improve performance of RefinedC using an opaque version of replicate / making (Z.to_nat num_priorities) opaque?
  [[rc::exists("i : Int")]]
    [[rc::inv_vars("typ : i @ int<i32>")]]
    [[rc::inv_vars(
        "fds : p @ &own<struct<struct_fd_scheduler,uninit<{mk_array_layout i32 16}>,{0} @ "
        "int<u64>,struct<struct_npfp_scheduler,array_p<{layout_of struct_callback}, "
        "{initial_callbacks i.toNat at_type (callback_t arrivals)}, {byte_table_size}>,"
        "uninit<{mk_array_layout struct_message_queue byte_table_size}>,"
        "{empty_prio_bitmap} @ prio_bitmap_t>>>")]]
    [[rc::constraints("{0 ≤ i ∧ i ≤ num_msg_types}")]]
  for(int typ = 0; typ < NUM_MESSAGE_TYPES; typ += 1) {
    fds->sched.callbacks[typ] = (struct callback) {0, nop_callback};
  }

  [[rc::exists("priority : Int")]]
    [[rc::inv_vars("prio : priority @ int<i32>")]]
    [[rc::inv_vars(
        "fds : p @ &own<struct<struct_fd_scheduler,uninit<{mk_array_layout i32 16}>,{0} @ "
        "int<u64>,struct<struct_npfp_scheduler,array<{layout_of struct_callback}, "
        "{initial_callbacks byte_table_size at_type (callback_t arrivals)}>,"
        "array_p<struct_message_queue, {initial_queues priority.toNat "
        "at_type (message_queue arrivals)}, {byte_table_size}>,{empty_prio_bitmap} @ prio_bitmap_t >>>")]]
    [[rc::constraints("{0 ≤ priority ∧ priority ≤ num_priorities}")]]
  for(int prio = 0; prio < NUM_PRIORITIES; prio += 1) {
    fds->sched.pending[prio] = (struct message_queue) {NULL, NULL};
    fds->sched.pending[prio].last = &fds->sched.pending[prio].first;
  }
}

[[rc::context("arrivals : PacketArrivals")]]
[[rc::parameters("fd_state : fd_sched", "p : loc", "fd : Int")]]
[[rc::args("p @ &own<fd_state @ fd_t<arrivals>>", "fd @ int<i32>")]]
[[rc::returns("{0} @ int<i32>")]]
[[rc::ensures("own p : {(fds_add_channel_func fd_state fd)} @ fd_t<arrivals>")]]
[[rc::requires("{fd_state.input_channels.length < 16}")]]
[[rc::tactics("liAllGoals (liTry (apply append_to_initialized_prefix; assumption))")]]

int fds_add_channel(struct fd_scheduler* fds, int fd) {
  assert(fds->num_channels < MAX_INPUT_CHANNELS);

  /* mark as nonblocking */
  int err = fcntl(fd, F_SETFL, O_NONBLOCK);
  if (err)
    return err;

  fds->input_channels[fds->num_channels] = fd;
  fds->num_channels++;

  return 0;
}

[[rc::context("arrivals : PacketArrivals")]]
[[rc::parameters("fds : fd_sched", "msg_type : Nat", "prio : Nat", "p : loc")]]
[[rc::args(
    "p @ &own<fds @ fd_t<arrivals>>", "msg_type @ int<u8>", "function_ptr<{fn(∀ (msg, _q) : message_data × loc; ty_of_rty (&own (msg @@ message "
    "arrivals (uninit void_ptr))); True) → ∃ () : Unit, ty_of_rty (int i32); True}>", "prio @ int<u8>")]]
[[rc::ensures("own p : {(fds_set_callback_func fds msg_type prio)} @ fd_t<arrivals>")]]
[[rc::requires("{msg_type < num_msg_types}")]]
[[rc::requires("{prio < num_priorities}")]]
[[rc::tactics("liAllGoals (liTry (exact Int.ofNat_lt.mp "
              "(show (prio : Int) < 256 from ‹(prio : Int) < num_priorities›)))")]]
void fds_set_callback(struct fd_scheduler* fds,
           message_type_t type, callback_fn_t f, priority_t prio) {
  fds->sched.callbacks[type] = (struct callback) {prio, f};
}

[[rc::context("model : {SchedulerModel GF}", "arrivals : PacketArrivals")]]
[[rc::instantiate("model := model", "arrivals := arrivals")]]
[[rc::parameters("fd_state : fd_sched", "p1 : loc", "fd : Int", "t1 : Nat", "errno : Int")]]
[[rc::args("p1 @ &own<fd_state @ fd_t<arrivals>>", "fd @ int<i32>")]]
[[rc::requires("[model.currReadIndex t1]")]]
[[rc::requires("[model.isErrno errno]")]]
[[rc::exists("n : Int")]]
[[rc::returns("{receive_status (arrivals.packetArrivals fd t1).isSome} @ int<i32>")]]
[[rc::ensures("[model.currReadIndex (t1 + 1)]")]]
[[rc::ensures("own p1 : {receive_one_message_func model.identifyType arrivals t1 fd fd_state} @ fd_t<arrivals>")]]
[[rc::ensures("[model.isErrno n]")]]
[[rc::ensures("{if (arrivals.packetArrivals fd t1).isSome then True else n = 80}")]]

static
int receive_one_message(struct fd_scheduler* fds, int fd) {
  /* NB: we really should use pre-allocated memory here to avoid page faults */
  struct message *msg = xmalloc(sizeof(*msg));

  /* we are not going to handle memory allocation failures */
  assert(msg);

  /* receive data from FD */
  int n = read(fd, &msg->data, MAX_MESSAGE_LEN);

  if (n < 0) {
    // FIXME: should handle closed FDs gracefully
    free(msg);
    return n;
  } else {
    msg->len = n;
    npfp_enqueue(&fds->sched, msg);
    return 0;
  }
}

// When the return value is non-negative it is a flag for whether we actually received a message otherwise it's an error flag (-1)
[[rc::context("model : {SchedulerModel GF}", "arrivals : PacketArrivals")]]
[[rc::instantiate("model := model", "arrivals := arrivals")]]
[[rc::parameters("fd_state : fd_sched", "p1 : loc", "fd : Int", "t1 : Nat", "errno : Int")]]
[[rc::args("p1 @ &own<fd_state @ fd_t<arrivals>>", "fd @ int<i32>")]]
[[rc::requires("[model.currReadIndex t1]")]]
[[rc::requires("[model.isErrno errno]")]]
[[rc::exists("m : Nat", "flag : Int", "errno : Int")]]
[[rc::returns("flag @ int<i32>")]]
[[rc::ensures("[model.currReadIndex (t1 + (m + 1))]")]]
[[rc::ensures("[model.isErrno errno]")]]
[[rc::ensures("{fd_has_n_msgs arrivals fd m t1}")]]
[[rc::ensures("{flag = bool_to_Z (decide (m ≠ 0))}")]]
[[rc::ensures(
    "own p1 : {receive_n_messages_func model.identifyType arrivals t1 fd fd_state (m + "
    "1)} @ fd_t<arrivals>")]]

[[rc::tactics("liAllGoals (first | exact first_reads | apply next_read <;> assumption "
              "| exact receive_step_eq (n := 0))")]]
static
int receive_messages(struct fd_scheduler* fds, int fd) {
  int err;
  int non_empty = 0;

  [[rc::exists("i : Nat", "err : Int", "flag : Int")]]
  [[rc::exists("fd_state_mid : fd_sched", "n : Int")]]
  [[rc::inv_vars("err : err @ int<i32>")]]
  [[rc::inv_vars("fds : p1 @ &own<fd_state_mid @ fd_t<arrivals>>")]]
  [[rc::inv_vars("non_empty : flag @ int<i32>")]]
  [[rc::constraints("[model.currReadIndex (t1 + (i + 1))]")]]
  [[rc::constraints("{err = receive_status (arrivals.packetArrivals fd (t1 + i)).isSome}")]]
  [[rc::constraints("{ flag = if (decide (i = 0)) then bool_to_Z (decide (err = 0)) else 1}")]]
  [[rc::constraints("{fd_state_mid = receive_n_messages_func model.identifyType arrivals t1 fd fd_state (i + 1)}")]]
  [[rc::constraints("[model.isErrno n]")]]
  [[rc::constraints("{if (arrivals.packetArrivals fd (t1 + i)).isSome then True else n = 80}")]]
  [[rc::constraints("{fd_has_at_least_n_msgs arrivals fd i t1}")]]
  do {
    err = receive_one_message(fds, fd);
    if (!err) non_empty = 1;
  }
  while (!err);

  if (errno == EWOULDBLOCK || errno == EAGAIN)
    /* nothing else to receive for now, this is fine */
    return non_empty;
  else
    return err;
}

// When the return value is non-negative it is a flag for whether we actually received a message otherwise it's an error flag (-1)
//all messages received on all channels till time t have been read and added to the scheduler
//calls recv messages on fd i for ni times
[[rc::context("model : {SchedulerModel GF}", "arrivals : PacketArrivals")]]
[[rc::instantiate("model := model", "arrivals := arrivals")]]
[[rc::parameters("fd_state : fd_sched", "p1 : loc", "t1 : Nat", "errno : Int")]]
[[rc::args("p1 @ &own<fd_state @ fd_t<arrivals>>")]]
[[rc::requires("[model.currReadIndex t1]")]]
[[rc::requires("[model.isErrno errno]")]]
[[rc::exists("ns : {List Nat}", "flag : Int", "errno : Int")]]
[[rc::returns("flag @ int<i32>")]]
[[rc::ensures("[model.currReadIndex (t1 + num_reads_for_ns ns)]")]]
[[rc::ensures("[model.isErrno errno]")]]
[[rc::ensures("{flag = bool_to_Z (ns.any (· != 0))}")]]
[[rc::ensures(
    "own p1 : {check_n_channels_func model.identifyType arrivals t1 fd_state "
    "(fd_state.input_channels.length) ns} @ fd_t<arrivals>")]]
[[rc::ensures("{fds_have_n_msgs arrivals (fd_state.input_channels) ns t1}")]]
[[rc::tactics("all_goals simp only [checked_prefix, scan_empty] at *")]]
[[rc::tactics("all_goals subst_vars")]]
[[rc::tactics("all_goals try simp only [check_channels_inputs, bool_flag_positive, decide_eq_true_eq, Classical.not_not] at *")]]
[[rc::tactics("all_goals first | solve_by_elim only [*, scan_reads_next, scan_state_next, flag_after_hit, flag_after_miss] "
              "| omega | (have hi : i = fd_state.input_channels.length := (by omega); simp_all only [List.take_length])")]]

static int check_channels(struct fd_scheduler* fds) {
  int fd, err, flag = 0;

  [[rc::exists("i : Nat", "errno : Int")]]
  [[rc::exists("fd_state_mid : fd_sched")]]
  [[rc::exists("ns : {List Nat}", "flag : Int")]]
  [[rc::inv_vars("ch : i @ int<u64>")]]
  [[rc::inv_vars("fds : p1 @ &own<fd_state_mid @ fd_t<arrivals>>")]]
  [[rc::inv_vars("flag : flag @ int<i32>")]]
  [[rc::constraints("[model.currReadIndex (t1 + (num_reads_for_ns ns))]")]]
  [[rc::constraints("[model.isErrno errno]")]]
  [[rc::constraints("{fds_have_n_msgs arrivals (fd_state.input_channels.take i) ns t1}")]]
  [[rc::constraints("{ flag = bool_to_Z (ns.any (· != 0))}")]]
  [[rc::constraints("{checked_prefix model.identifyType arrivals t1 fd_state i ns fd_state_mid}")]]
  [[rc::constraints("{(0 ≤ i ∧ i ≤ fd_state.input_channels.length)}")]]
  for (nfds_t ch = 0; ch < fds->num_channels; ch++) {
    fd = fds->input_channels[ch];
    err = receive_messages(fds, fd);
    if (err < 0)
      return err;
    if (err > 0)
      flag = 1;
  }
  return flag;
}

[[rc::context("model : {SchedulerModel GF}", "arrivals : PacketArrivals")]]
[[rc::instantiate("model := model", "arrivals := arrivals")]]
[[rc::parameters("fd_state : fd_sched", "p1 : loc", "t1 : Nat", "errno : Int")]]
[[rc::args("p1 @ &own<fd_state @ fd_t<arrivals>>")]]
[[rc::requires("[model.currReadIndex t1]")]]
[[rc::requires("[model.isErrno errno]")]]
[[rc::exists("ns_list : {List (List Nat)}")]]
[[rc::returns("{0} @ int<i32>")]]
[[rc::ensures("[model.currReadIndex (t1 + num_reads_for_ns_list ns_list)]")]]
[[rc::ensures(
    "own p1 : {check_channels_until_empty_func model.identifyType arrivals t1 fd_state "
    "ns_list} @ fd_t<arrivals>")]]
[[rc::ensures("{fds_have_ns_list_msgs_done arrivals (fd_state.input_channels) ns_list t1}")]]

[[rc::tactics("liAllGoals (first | exact bool_flag_ge_zero _ | exact (round_snoc ..).symm "
              "| apply record_first; assumption "
              "| apply record_round <;> first | assumption | apply reads_on_original_channels; assumption "
              "| exact unfinished_history (by assumption) (by assumption))")]]
int check_channels_until_empty(struct fd_scheduler* fds){
  int err;

  [[rc::exists("err : Int", "errno : Int")]]
  [[rc::exists("fd_state_mid : fd_sched")]]
  [[rc::exists("ns_list : {List (List Nat)}", "flag : Int")]]
  [[rc::inv_vars("err : err @ int<i32>")]]
  [[rc::inv_vars("fds : p1 @ &own<fd_state_mid @ fd_t<arrivals>>")]]
  [[rc::constraints("{0 ≤ err}")]]
  [[rc::constraints("[model.currReadIndex (t1 + (num_reads_for_ns_list ns_list))]")]]
  [[rc::constraints("[model.isErrno errno]")]]
  [[rc::constraints(
      "{if (decide (err = 0)) then fds_have_ns_list_msgs_done arrivals "
      "(fd_state.input_channels) ns_list t1 else fds_have_ns_list_msgs arrivals "
      "(fd_state.input_channels) ns_list t1}")]]
  [[rc::constraints(
      "{fd_state_mid = check_channels_until_empty_func model.identifyType arrivals t1 "
      "fd_state ns_list}")]]
  do {
    err = check_channels(fds);
    if (err < 0)
      return err;
  } while (err > 0);

  return err;
}

// fds after one iteration will just be (npfp_dequeue (check_channels fds))
int fds_run(struct fd_scheduler *fds) {
  int err;

  assert(fds->num_channels > 0);

  while (1) {
    do {
      /* receive messages on all channels */
      err = check_channels_until_empty(fds);

      /* get the highest-priority message */
      struct message *msg = npfp_dequeue(&fds->sched);

      /* if there is no message, wait for new input */
      if (!msg)
        break;

      /* consume the message */
      err = npfp_dispatch(&fds->sched, msg);

      /* release the memory */
      free(msg);

      /* terminate if the callback failed for some reason */
      if (err)
        return err;
    } while (!err);
  }
}
