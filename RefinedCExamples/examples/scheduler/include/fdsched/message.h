#pragma once
/* Adapted from upstream's examples/scheduler/include/fdsched/message.h (RefinedC 2e89846b, BSD: docs/licenses/RefinedC-BSD.txt): the annotations are in Lean syntax, and the contracts are restated over a model of packet arrivals where upstream's rest on four axioms; the C is unchanged. RefinedCExamples/README.md says what the proofs are. */
#include <assert.h>
#include <stdint.h>
#include <stddef.h>

/* message type, for the user-defined way of mapping input to callbacks */
typedef uint8_t message_type_t;
#define NUM_MESSAGE_TYPES (UINT8_MAX + 1)

//@rc::import scheduler_interface from RefinedCExamples.examples.scheduler.src.fdsched
//@rc::import basic_definitions from RefinedCExamples.examples.scheduler.src.fdsched
//@rc::import message_extra from RefinedCExamples.examples.scheduler.src.fdsched

/* a message that was received via some input channel */
struct [[rc::parameters("arrivals : PacketArrivals", "cont : {RefinedType GF}")]]
       [[rc::refined_by("data : message_data")]] message {
  [[rc::field("{data.m_type} @ int<u8>")]]
  message_type_t type;
  [[rc::field("{data.m_length} @ int<u64>")]]
  size_t len;

  /* embedded singly linked list of messages */
  [[rc::field("cont")]]
  struct message *next;

#define MAX_MESSAGE_LEN (4096 - sizeof(message_type_t) - sizeof(size_t) - sizeof(struct message*))
  [[rc::field("array_p<u8,{(get_packet_data arrivals data.m_id) at_type int u8},{Int.toNat max_msg_len}>")]]
  uint8_t data[MAX_MESSAGE_LEN];
};

/* interface: we expect the user to provide an implementation of this
   function */
[[rc::context("model : {SchedulerModel GF}", "arrivals : PacketArrivals")]]
[[rc::parameters("msg : message_data", "q : loc")]]
[[rc::args(
    "q @ &own<struct<struct_message,uninit<u8>,{msg.m_length} @ int<u64>,uninit<void*>,"
    "array_p<u8, {(get_packet_data arrivals msg.m_id) at_type int u8},{Int.toNat "
    "max_msg_len}>>>")]]
[[rc::returns("{model.identifyType msg.m_id} @ int<u8>")]]
[[rc::ensures(
    "own q : struct<struct_message,uninit<u8>,{msg.m_length} @ int<u64>,uninit<void*>,"
    "array_p<u8,{get_packet_data arrivals msg.m_id at_type (int u8)},{Int.toNat "
    "max_msg_len}>>")]]
message_type_t message_identify_type(struct message* msg);

/* a simple FIFO queue of messages */
struct [[rc::parameters("arrivals : PacketArrivals")]]
       [[rc::refined_by("messages : {List message_data}")]]
       [[rc::typedef("message_queue : ∃ p. own_constrained<tyown_constraint<p, null>, ...>")]]
    message_queue {
  [[rc::field(
      "tyfold<{messages.map (fun data cont => ty_of_rty (&own (malloced (ly_size "
      "struct_message) (data @@ message arrivals cont))))}, place<p>>")]]
  struct message *first;
  [[rc::field("&own<place<p>>")]]
  struct message **last;
};

/* enqueue at end */
[[rc::context("arrivals : PacketArrivals")]]
[[rc::parameters("data : {List message_data}", "msg : message_data", "q : loc")]]
[[rc::args(
    "q @ &own<data @ message_queue<arrivals>>", "&own<malloced<{ly_size struct_message}, msg @ message<arrivals, uninit<void*>>>>")]]
[[rc::ensures("own q : {data ++ [msg]} @ message_queue<arrivals>")]]
static inline
void message_queue_add(struct message_queue *q, struct message *msg) {
  msg->next = NULL;
  *q->last = msg;
  q->last = &msg->next;
}

/* predicate: is the queue empty? */
[[rc::context("arrivals : PacketArrivals")]]
[[rc::parameters("data : {List message_data}", "q : loc")]]
[[rc::args("q @ &own<data @ message_queue<arrivals>>")]]
[[rc::returns("{decide (data = [])} @ boolean<i32>")]]
[[rc::ensures("own q : data @ message_queue<arrivals>")]]
static inline
int message_queue_empty(struct message_queue *q) {
  return q->first == NULL;
}

/* dequeue from front */
[[rc::context("arrivals : PacketArrivals")]]
[[rc::instantiate("arrivals := arrivals")]]
[[rc::parameters("data : {List message_data}", "q : loc")]]
[[rc::args("q @ &own<data @ message_queue<arrivals>>")]]
[[rc::requires("{data ≠ []}")]]
[[rc::returns(
    "{data.head?} @ optionalO<λ msg1. &own<malloced<{ly_size struct_message}, msg1 @ "
    "message<arrivals, uninit<void*>>>>>")]]
[[rc::ensures("own q : {data.tail} @ message_queue<arrivals>")]]
static inline
struct message* message_queue_remove(struct message_queue *q) {
  assert(!message_queue_empty(q));

  struct message* head = q->first;

  /* check if we're emptying the queue */
  if (head->next == NULL) {
    /* the queue is now empty */
    q->first = NULL;
    q->last = &q->first;
  } else {
    q->first = head->next;
  }
  return head;
}
