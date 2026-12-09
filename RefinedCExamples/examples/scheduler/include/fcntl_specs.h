#pragma once
/* Adapted from upstream's examples/scheduler/include/fcntl_specs.h (RefinedC 2e89846b, BSD: docs/licenses/RefinedC-BSD.txt): the annotations are in Lean syntax, and the contracts are restated over a model of packet arrivals where upstream's rest on four axioms; the C is unchanged. RefinedCExamples/README.md says what the proofs are. */
//@rc::inlined
//@ abbrev F_SETFL : Int := 4
//@ abbrev O_NONBLOCK : Int := 2048
//@rc::end

[[rc::args("int<i32>", "{F_SETFL} @ int<i32>", "{O_NONBLOCK} @ int<i32>")]]
[[rc::returns("{0} @ int<i32>")]]
int fcntl(int fildes, int cmd, int flag);
