import RefinedC.Typing

/-! RefinedC 2e89846b, scheduler/axioms.v. The upstream parameters are fields
of an explicit model. Each client supplies the classifier bound as a proof. -/
namespace RefinedCExamples.examples.scheduler.src.fdsched.scheduler_interface
open RefinedC.Caesium RefinedC.Iris Iris

structure PacketID where
  fd : Int
  readIndex : Nat
  deriving DecidableEq, Inhabited

structure ByteBound (classify : PacketID → Nat) : Prop where
  lt_succ (id : PacketID) : (classify id : Int) < max_int u8 + 1

structure SchedulerModel (GF : BundledGFunctors) where
  identifyType : PacketID → Nat
  bounded : ByteBound identifyType
  currReadIndex : Nat → IProp GF
  isErrno : Int → IProp GF

end RefinedCExamples.examples.scheduler.src.fdsched.scheduler_interface
