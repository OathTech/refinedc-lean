#pragma once
/* Adapted from upstream's examples/scheduler/include/fdsched/scheduler.h (RefinedC 2e89846b, BSD: docs/licenses/RefinedC-BSD.txt): the annotations are in Lean syntax, and the contracts are restated over a model of packet arrivals where upstream's rest on four axioms; the C is unchanged. RefinedCExamples/README.md says what the proofs are. */
#include "fdsched/message.h"
#include "fdsched/priority.h"

//@rc::import scheduler_extra from RefinedCExamples.examples.scheduler.src.fdsched

typedef int (*callback_fn_t)(struct message *);

struct [[rc::parameters("arrivals : PacketArrivals")]]
       [[rc::refined_by("priority : Nat")]]
       [[rc::typedef("callback_t : ...")]]
       [[rc::constraints("{0 ≤ priority ∧ priority < 256}")]] callback {
  [[rc::field("priority @int<u8>")]]
  priority_t prio;
  [[rc::field(
      "function_ptr<{fn(∀ (msg, _q) : message_data × loc; ty_of_rty (&own (msg @@ message "
      "arrivals (uninit void_ptr))); True) → ∃ () : Unit, ty_of_rty (int i32); True}>")]]
  callback_fn_t f;
};

/* state of the non-preemptive fixed-priority scheduler */
typedef struct [[rc::parameters("arrivals : PacketArrivals")]]
       [[rc::refined_by("npfp_scheduler : npfp_sched")]]
               [[rc::typedef("npfp_t : ...")]]
npfp_scheduler {
  /* the registered callbacks */
  [[rc::field("array<struct_callback, {npfp_scheduler.callbacks at_type (callback_t arrivals)}>")]]
  struct callback callbacks[NUM_MESSAGE_TYPES];

  /* pending callback activations */
  [[rc::field("array<struct_message_queue, {npfp_scheduler.msg_qs at_type (message_queue arrivals)}>")]]
  struct message_queue pending[NUM_PRIORITIES];

  /* which priority levels are non-empty? */
  [[rc::field("{create_bitmap (npfp_scheduler.msg_qs)} @ prio_bitmap_t")]]
  prio_bitmap_t prio_levels;
} npfp;

[[rc::context("model : {SchedulerModel GF}", "arrivals : PacketArrivals")]]
[[rc::instantiate("model := model", "arrivals := arrivals")]]
[[rc::parameters("m_len : Int", "l1 : loc", "l2 : loc", "sched_state : npfp_sched", "id : PacketID")]]
[[rc::args(
    "l1 @ &own<sched_state @ npfp_t<arrivals>>", "l2 @ &own<malloced<{ly_size struct_message}, struct<struct_message,uninit<u8>,m_len "
    "@ int<u64>,uninit<void*>,array_p<u8,{get_packet_data arrivals id at_type (int u8)},"
    "{Int.toNat max_msg_len}>>>>")]]
[[rc::ensures(
    "own l1 : {npfp_enqueue_func model.identifyType sched_state ⟨model.identifyType id, "
    "m_len, id⟩} @ npfp_t<arrivals>")]]

[[rc::tactics("all_goals (first | with_reducible exact model.bounded.lt_succ _ | skip)")]]
[[rc::tactics(
    "all_goals (first | (with_reducible change (_ : Int) < num_priorities); change (_ : "
    "Int) < 256; omega | skip)")]]
[[rc::tactics(
    "all_goals (simp_all only [npfp_enqueue_func, update_msg_type, set_msg_type, "
    "get_priority, Option.getD_some, add_msg_to_scheduler])")]]
[[rc::tactics(
    "all_goals (first | with_reducible exact npfp_enqueue_add_msg_to_q1 _ _ _ _ rfl | "
    "apply add_msg_to_q_lookup <;> assumption | with_reducible exact "
    "npfp_enqueue_create_bitmap_addmsg _ _ _ _ rfl | (apply "
    "npfp_enqueue_create_bitmap_addmsg2 _ _ _ _ rfl; exact "
    "(List.getElem?_eq_some_iff.mp (by assumption)).1))")]]
static inline
void npfp_enqueue(struct npfp_scheduler *sched, struct message* msg) {
  /* identify the type of message we're looking at */
  msg->type = message_identify_type(msg);
  /* look up the fixed priority of such messages */
  priority_t msg_prio = sched->callbacks[msg->type].prio;
  /* add it to the appropriate queue */
  message_queue_add(&sched->pending[msg_prio], msg);
  /* note that the queue isn't empty anymore */
  priority_level_set(&sched->prio_levels, msg_prio);
}

[[rc::context("arrivals : PacketArrivals")]]
[[rc::instantiate("arrivals := arrivals")]]
[[rc::parameters("l1 : loc", "sched_state : npfp_sched")]]
[[rc::args("l1 @ &own<sched_state @ npfp_t<arrivals>>")]]
[[rc::ensures("own l1 : {npfp_dequeue_func sched_state} @ npfp_t<arrivals>")]]
[[rc::returns(
    "{get_highest_prio_msg sched_state} @ optionalO<λ msg. &own<malloced<{ly_size "
    "struct_message}, msg @ message<arrivals, uninit<void*>>>>>")]]

[[rc::tactics("all_goals solve_by_elim only [*, Int.le_of_not_gt, npfp_dequeue_nonempty, "
              "get_highest_prio_msg_is_head, npfp_dequeue_qs_equiv, npfp_dequeue_head_tail, "
              "npfp_dequeue_create_bitmap_equiv, npfp_dequeue_create_bitmap_false, npfp_dequeue_bitmap_unchanged]")]]
static inline
struct message* npfp_dequeue(struct npfp_scheduler *sched) {
  /* figure out top pending priority level */
  int top_prio = highest_pending_priority(&sched->prio_levels);
  if (priority_search_none_found(top_prio))
    return NULL;
  else {
    /* dequeue the highest-priority message */
    struct message *msg = message_queue_remove(&sched->pending[top_prio]);

    /* check if we have to clear the priority bit */
    if (message_queue_empty(&sched->pending[top_prio])) {
      /* note that the queue is now empty */
      priority_level_clear(&sched->prio_levels, top_prio);
    }

    return msg;
  }
}

static inline
int npfp_dispatch(struct npfp_scheduler *sched, struct message *msg) {
  return sched->callbacks[msg->type].f(msg);
}
