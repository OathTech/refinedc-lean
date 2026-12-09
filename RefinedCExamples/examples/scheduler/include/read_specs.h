#pragma once
/* Adapted from upstream's examples/scheduler/include/read_specs.h (RefinedC 2e89846b, BSD: docs/licenses/RefinedC-BSD.txt): the annotations are in Lean syntax, and the contracts are restated over a model of packet arrivals where upstream's rest on four axioms; the C is unchanged. RefinedCExamples/README.md says what the proofs are. */
//@rc::import fdsched_extra from RefinedCExamples.examples.scheduler.src.fdsched
//@rc::import basic_definitions from RefinedCExamples.examples.scheduler.src.fdsched
//@rc::import scheduler_addition from RefinedCExamples.examples.scheduler.src.fdsched (for proofs only)

// This specification assumes that `__builtin_errno` returns a newly allocated pointer on each call (due to the &own in the returns). This is not very realistic, but it does not influence the verification much.
// TODO: make this specification more realistic
[[rc::context("model : {SchedulerModel GF}")]]
[[rc::parameters("n : Int")]]
[[rc::requires("[model.isErrno n]")]]
[[rc::returns("&own<n @ int<i32>>")]]
[[rc::ensures("[model.isErrno n]")]]
extern int *__builtin_errno(void);

[[rc::context("model : {SchedulerModel GF}", "arrivals : PacketArrivals")]]
[[rc::parameters("_data : {List Int}", "fd : Int", "l : loc", "t1 : Nat", "errno : Int")]]
[[rc::args(
    "fd @ int<i32>", "l @ &own<{uninit (mk_array_layout u8 (Int.toNat max_msg_len))}>", "max_msg_len @ int<size_t>")]]
[[rc::requires("[model.isErrno errno]")]]
[[rc::requires("[model.currReadIndex t1]")]]
[[rc::ensures("[model.currReadIndex (t1 + 1)]")]]
[[rc::exists("n : Int", "pckt : PacketID")]]
[[rc::returns("{read_result arrivals fd t1 pckt} @ int<i64>")]]
[[rc::ensures("own l : array_p<u8, {get_packet_data arrivals pckt at_type (int u8)}, {Int.toNat max_msg_len}>")]]
[[rc::ensures("[model.isErrno n]")]]
[[rc::ensures("{if (arrivals.packetArrivals fd t1).isSome then True else n = EWOULDBLOCK}")]]
[[rc::ensures("{pckt = ⟨fd, t1⟩}")]]
ssize_t read(int fd, void* data, size_t msg_len);
