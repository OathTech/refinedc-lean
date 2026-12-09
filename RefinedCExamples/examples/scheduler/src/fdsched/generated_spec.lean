import RefinedC.Compat  -- the verifier's library: registers the proof search and the tactics (scripts/refinedc-lean)
import RefinedC.Typing
import RefinedC.Typing.GeneratedContext
import RefinedCExamples.examples.scheduler.src.fdsched.generated_code
import RefinedCExamples.examples.scheduler.src.fdsched.scheduler_interface
import RefinedCExamples.examples.scheduler.src.fdsched.basic_definitions
import RefinedCExamples.examples.scheduler.src.fdsched.message_extra
import RefinedC.Caesium.builtins_specs
import RefinedC.Typing.BuiltinsSpecs
import RefinedCExamples.examples.scheduler.src.fdsched.priority_extra
import RefinedCExamples.examples.scheduler.src.fdsched.scheduler_extra
import RefinedCExamples.examples.scheduler.src.fdsched.fdsched_extra
import RefinedCExamples.examples.scheduler.src.fdsched.fdsched_extra
import RefinedCExamples.examples.scheduler.src.fdsched.basic_definitions
import RefinedC.Typing.Malloc
import RefinedCExamples.examples.scheduler.src.fdsched.fdsched_extra
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing Iris Iris.BI
open RefinedCExamples.examples.scheduler.src.fdsched.generated_code
open RefinedCExamples.examples.scheduler.src.fdsched.scheduler_interface RefinedCExamples.examples.scheduler.src.fdsched.basic_definitions RefinedCExamples.examples.scheduler.src.fdsched.message_extra RefinedCExamples.examples.scheduler.src.fdsched.priority_extra RefinedCExamples.examples.scheduler.src.fdsched.scheduler_extra RefinedCExamples.examples.scheduler.src.fdsched.fdsched_extra
namespace RefinedCExamples.examples.scheduler.src.fdsched.generated_spec

/- Generated from [examples/scheduler/src/fdsched.c]. -/
section spec
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]
  variable [MallocG GF]

  /- Inlined code. -/

   abbrev F_SETFL : Int := 4
   abbrev O_NONBLOCK : Int := 2048

  /- Definition of type [message]. -/
  def message_rec : (message_data × PacketArrivals × (RefinedType GF) → RefinedType GF) → (message_data × PacketArrivals × (RefinedType GF) → RefinedType GF) := (fun _self patt__ =>
    let data := patt__.1;
    let arrivals := patt__.2.1;
    let cont := patt__.2.2;
    struct struct_message [
      ((data.m_type) @@ (int (u8))) ,
      ((data.m_length) @@ (int (u64))) ,
      (cont) ,
      (array_p (u8) ((get_packet_data arrivals data.m_id) at_type int u8) (Int.toNat max_msg_len))
    ]
  )
  hint_opaque message_rec : typeclass_instances

  @[li_instance] instance message_rec_le : TypeMono (GF := GF) message_rec := by solve_type_proper

  def message (arrivals : PacketArrivals) (cont : RefinedType GF) : RType GF (message_data) := {
    rty r__ := message_rec (type_fixpoint message_rec) (r__, arrivals, cont)
  }

  rc_omit_unused [GlobalG GF] [MallocG GF] in
  theorem message_unfold (arrivals : PacketArrivals) (cont : RefinedType GF) (data : message_data):
    TypeEquiv (GF := GF) (data @@ message arrivals cont) (
      struct struct_message [
        ((data.m_type) @@ (int (u8))) ,
        ((data.m_length) @@ (int (u64))) ,
        (cont) ,
        (array_p (u8) ((get_packet_data arrivals data.m_id) at_type int u8) (Int.toNat max_msg_len))
      ]
    )
  := by apply (type_fixpoint_unfold2 message_rec (data, arrivals, cont))

  @[reducible] def message_simplify_hyp_place_inst_generated (arrivals : PacketArrivals) (cont : RefinedType GF) (data : message_data) :=
    [instance simplify_hyp_place_eq _ _ (message_unfold (GF := GF) (arrivals : PacketArrivals) (cont : RefinedType GF) data) with 100]
  attribute [instance 1001 - 0, li_instance] message_simplify_hyp_place_inst_generated
  @[reducible] def message_simplify_goal_place_inst_generated (arrivals : PacketArrivals) (cont : RefinedType GF) (data : message_data) :=
    [instance simplify_goal_place_eq _ _ (message_unfold (GF := GF) (arrivals : PacketArrivals) (cont : RefinedType GF) data) with 100]
  attribute [instance 1001 - 0, li_instance] message_simplify_goal_place_inst_generated

  @[reducible] def message_simplify_hyp_val_inst_generated (arrivals : PacketArrivals) (cont : RefinedType GF) (data : message_data) :=
    [instance simplify_hyp_val_eq _ _ (message_unfold (GF := GF) (arrivals : PacketArrivals) (cont : RefinedType GF) data) with 100]
  attribute [instance 1001 - 0, li_instance] message_simplify_hyp_val_inst_generated
  @[reducible] def message_simplify_goal_val_inst_generated (arrivals : PacketArrivals) (cont : RefinedType GF) (data : message_data) :=
    [instance simplify_goal_val_eq _ _ (message_unfold (GF := GF) (arrivals : PacketArrivals) (cont : RefinedType GF) data) with 100]
  attribute [instance 1001 - 0, li_instance] message_simplify_goal_val_inst_generated

  /- Definition of type [message_queue]. -/
  def message_queue_rec : ((List message_data) × PacketArrivals → RefinedType GF) → ((List message_data) × PacketArrivals → RefinedType GF) := (fun _self patt__ =>
    let messages := patt__.1;
    let arrivals := patt__.2;
    (∃ₜ p, own_constrained (tyown_constraint (p) (null)) (
      struct struct_message_queue [
        (ty_of_rty (tyfold (messages.map (fun data cont => ty_of_rty (&own (malloced (ly_size struct_message) (data @@ message arrivals cont))))) (place (p)))) ,
        (ty_of_rty (&own (place (p))))
      ]
    ))
  )
  hint_opaque message_queue_rec : typeclass_instances

  @[li_instance] instance message_queue_rec_le : TypeMono (GF := GF) message_queue_rec := by solve_type_proper

  def message_queue (arrivals : PacketArrivals) : RType GF ((List message_data)) := {
    rty r__ := message_queue_rec (type_fixpoint message_queue_rec) (r__, arrivals)
  }

  rc_omit_unused [GlobalG GF] in
  theorem message_queue_unfold (arrivals : PacketArrivals) (messages : (List message_data)):
    TypeEquiv (GF := GF) (messages @@ message_queue arrivals) (
      (∃ₜ p, own_constrained (tyown_constraint (p) (null)) (
        struct struct_message_queue [
          (ty_of_rty (tyfold (messages.map (fun data cont => ty_of_rty (&own (malloced (ly_size struct_message) (data @@ message arrivals cont))))) (place (p)))) ,
          (ty_of_rty (&own (place (p))))
        ]
      ))
    )
  := by apply (type_fixpoint_unfold2 message_queue_rec (messages, arrivals))

  @[reducible] def message_queue_simplify_hyp_place_inst_generated (arrivals : PacketArrivals) (messages : (List message_data)) :=
    [instance simplify_hyp_place_eq _ _ (message_queue_unfold (GF := GF) (arrivals : PacketArrivals) messages) with 100]
  attribute [instance 1001 - 0, li_instance] message_queue_simplify_hyp_place_inst_generated
  @[reducible] def message_queue_simplify_goal_place_inst_generated (arrivals : PacketArrivals) (messages : (List message_data)) :=
    [instance simplify_goal_place_eq _ _ (message_queue_unfold (GF := GF) (arrivals : PacketArrivals) messages) with 100]
  attribute [instance 1001 - 0, li_instance] message_queue_simplify_goal_place_inst_generated

  @[reducible] def message_queue_simplify_hyp_val_inst_generated (arrivals : PacketArrivals) (messages : (List message_data)) :=
    [instance simplify_hyp_val_eq _ _ (message_queue_unfold (GF := GF) (arrivals : PacketArrivals) messages) with 100]
  attribute [instance 1001 - 0, li_instance] message_queue_simplify_hyp_val_inst_generated
  @[reducible] def message_queue_simplify_goal_val_inst_generated (arrivals : PacketArrivals) (messages : (List message_data)) :=
    [instance simplify_goal_val_eq _ _ (message_queue_unfold (GF := GF) (arrivals : PacketArrivals) messages) with 100]
  attribute [instance 1001 - 0, li_instance] message_queue_simplify_goal_val_inst_generated

  /- Definition of type [prio_bitmap_t]. -/
  def prio_bitmap_t_rec : ((List Bool) → RefinedType GF) → ((List Bool) → RefinedType GF) := (fun _self bitmap =>
    (
      constrained (struct struct_prio_bitmap [
        (array (u64) (encode_prio_bitmap bitmap at_type int u64))
      ]) iprop(
        ⌜bitmap.length = Int.toNat num_priorities⌝
      )
    )
  )
  hint_opaque prio_bitmap_t_rec : typeclass_instances

  @[li_instance] instance prio_bitmap_t_rec_le : TypeMono (GF := GF) prio_bitmap_t_rec := by solve_type_proper

  def prio_bitmap_t : RType GF ((List Bool)) := {
    rty r__ := prio_bitmap_t_rec (type_fixpoint prio_bitmap_t_rec) r__
  }

  rc_omit_unused [GlobalG GF] [MallocG GF] in
  theorem prio_bitmap_t_unfold (bitmap : (List Bool)):
    TypeEquiv (GF := GF) (bitmap @@ prio_bitmap_t) (
      (
        constrained (struct struct_prio_bitmap [
          (array (u64) (encode_prio_bitmap bitmap at_type int u64))
        ]) iprop(
          ⌜bitmap.length = Int.toNat num_priorities⌝
        )
      )
    )
  := by apply (type_fixpoint_unfold2 prio_bitmap_t_rec bitmap)

  @[reducible] def prio_bitmap_t_simplify_hyp_place_inst_generated (bitmap : (List Bool)) :=
    [instance simplify_hyp_place_eq _ _ (prio_bitmap_t_unfold (GF := GF) bitmap) with 100]
  attribute [instance 1001 - 0, li_instance] prio_bitmap_t_simplify_hyp_place_inst_generated
  @[reducible] def prio_bitmap_t_simplify_goal_place_inst_generated (bitmap : (List Bool)) :=
    [instance simplify_goal_place_eq _ _ (prio_bitmap_t_unfold (GF := GF) bitmap) with 100]
  attribute [instance 1001 - 0, li_instance] prio_bitmap_t_simplify_goal_place_inst_generated

  @[reducible] def prio_bitmap_t_simplify_hyp_val_inst_generated (bitmap : (List Bool)) :=
    [instance simplify_hyp_val_eq _ _ (prio_bitmap_t_unfold (GF := GF) bitmap) with 100]
  attribute [instance 1001 - 0, li_instance] prio_bitmap_t_simplify_hyp_val_inst_generated
  @[reducible] def prio_bitmap_t_simplify_goal_val_inst_generated (bitmap : (List Bool)) :=
    [instance simplify_goal_val_eq _ _ (prio_bitmap_t_unfold (GF := GF) bitmap) with 100]
  attribute [instance 1001 - 0, li_instance] prio_bitmap_t_simplify_goal_val_inst_generated

  /- Definition of type [callback_t]. -/
  def callback_t_rec : (Nat × PacketArrivals → RefinedType GF) → (Nat × PacketArrivals → RefinedType GF) := (fun _self patt__ =>
    let priority := patt__.1;
    let arrivals := patt__.2;
    (
      constrained (struct struct_callback [
        (priority @@ (int (u8))) ,
        (ty_of_rty (function_ptr (fn(∀ (msg, _q) : message_data × loc; ty_of_rty (&own (msg @@ message arrivals (uninit void_ptr))); True) → ∃ () : Unit, ty_of_rty (int i32); True)))
      ]) iprop(
        ⌜0 ≤ priority ∧ priority < 256⌝
      )
    )
  )
  hint_opaque callback_t_rec : typeclass_instances

  @[li_instance] instance callback_t_rec_le : TypeMono (GF := GF) callback_t_rec := by solve_type_proper

  def callback_t (arrivals : PacketArrivals) : RType GF (Nat) := {
    rty r__ := callback_t_rec (type_fixpoint callback_t_rec) (r__, arrivals)
  }

  rc_omit_unused [GlobalG GF] [MallocG GF] in
  theorem callback_t_unfold (arrivals : PacketArrivals) (priority : Nat):
    TypeEquiv (GF := GF) (priority @@ callback_t arrivals) (
      (
        constrained (struct struct_callback [
          (priority @@ (int (u8))) ,
          (ty_of_rty (function_ptr (fn(∀ (msg, _q) : message_data × loc; ty_of_rty (&own (msg @@ message arrivals (uninit void_ptr))); True) → ∃ () : Unit, ty_of_rty (int i32); True)))
        ]) iprop(
          ⌜0 ≤ priority ∧ priority < 256⌝
        )
      )
    )
  := by apply (type_fixpoint_unfold2 callback_t_rec (priority, arrivals))

  @[reducible] def callback_t_simplify_hyp_place_inst_generated (arrivals : PacketArrivals) (priority : Nat) :=
    [instance simplify_hyp_place_eq _ _ (callback_t_unfold (GF := GF) (arrivals : PacketArrivals) priority) with 100]
  attribute [instance 1001 - 0, li_instance] callback_t_simplify_hyp_place_inst_generated
  @[reducible] def callback_t_simplify_goal_place_inst_generated (arrivals : PacketArrivals) (priority : Nat) :=
    [instance simplify_goal_place_eq _ _ (callback_t_unfold (GF := GF) (arrivals : PacketArrivals) priority) with 100]
  attribute [instance 1001 - 0, li_instance] callback_t_simplify_goal_place_inst_generated

  @[reducible] def callback_t_simplify_hyp_val_inst_generated (arrivals : PacketArrivals) (priority : Nat) :=
    [instance simplify_hyp_val_eq _ _ (callback_t_unfold (GF := GF) (arrivals : PacketArrivals) priority) with 100]
  attribute [instance 1001 - 0, li_instance] callback_t_simplify_hyp_val_inst_generated
  @[reducible] def callback_t_simplify_goal_val_inst_generated (arrivals : PacketArrivals) (priority : Nat) :=
    [instance simplify_goal_val_eq _ _ (callback_t_unfold (GF := GF) (arrivals : PacketArrivals) priority) with 100]
  attribute [instance 1001 - 0, li_instance] callback_t_simplify_goal_val_inst_generated

  /- Definition of type [npfp_t]. -/
  def npfp_t_rec : (npfp_sched × PacketArrivals → RefinedType GF) → (npfp_sched × PacketArrivals → RefinedType GF) := (fun _self patt__ =>
    let npfp_scheduler := patt__.1;
    let arrivals := patt__.2;
    (
      struct struct_npfp_scheduler [
        (array (struct_callback) (npfp_scheduler.callbacks at_type (callback_t arrivals))) ,
        (array (struct_message_queue) (npfp_scheduler.msg_qs at_type (message_queue arrivals))) ,
        ((create_bitmap (npfp_scheduler.msg_qs)) @@ (prio_bitmap_t))
      ]
    )
  )
  hint_opaque npfp_t_rec : typeclass_instances

  @[li_instance] instance npfp_t_rec_le : TypeMono (GF := GF) npfp_t_rec := by solve_type_proper

  def npfp_t (arrivals : PacketArrivals) : RType GF (npfp_sched) := {
    rty r__ := npfp_t_rec (type_fixpoint npfp_t_rec) (r__, arrivals)
  }

  rc_omit_unused [GlobalG GF] in
  theorem npfp_t_unfold (arrivals : PacketArrivals) (npfp_scheduler : npfp_sched):
    TypeEquiv (GF := GF) (npfp_scheduler @@ npfp_t arrivals) (
      (
        struct struct_npfp_scheduler [
          (array (struct_callback) (npfp_scheduler.callbacks at_type (callback_t arrivals))) ,
          (array (struct_message_queue) (npfp_scheduler.msg_qs at_type (message_queue arrivals))) ,
          ((create_bitmap (npfp_scheduler.msg_qs)) @@ (prio_bitmap_t))
        ]
      )
    )
  := by apply (type_fixpoint_unfold2 npfp_t_rec (npfp_scheduler, arrivals))

  @[reducible] def npfp_t_simplify_hyp_place_inst_generated (arrivals : PacketArrivals) (npfp_scheduler : npfp_sched) :=
    [instance simplify_hyp_place_eq _ _ (npfp_t_unfold (GF := GF) (arrivals : PacketArrivals) npfp_scheduler) with 100]
  attribute [instance 1001 - 0, li_instance] npfp_t_simplify_hyp_place_inst_generated
  @[reducible] def npfp_t_simplify_goal_place_inst_generated (arrivals : PacketArrivals) (npfp_scheduler : npfp_sched) :=
    [instance simplify_goal_place_eq _ _ (npfp_t_unfold (GF := GF) (arrivals : PacketArrivals) npfp_scheduler) with 100]
  attribute [instance 1001 - 0, li_instance] npfp_t_simplify_goal_place_inst_generated

  @[reducible] def npfp_t_simplify_hyp_val_inst_generated (arrivals : PacketArrivals) (npfp_scheduler : npfp_sched) :=
    [instance simplify_hyp_val_eq _ _ (npfp_t_unfold (GF := GF) (arrivals : PacketArrivals) npfp_scheduler) with 100]
  attribute [instance 1001 - 0, li_instance] npfp_t_simplify_hyp_val_inst_generated
  @[reducible] def npfp_t_simplify_goal_val_inst_generated (arrivals : PacketArrivals) (npfp_scheduler : npfp_sched) :=
    [instance simplify_goal_val_eq _ _ (npfp_t_unfold (GF := GF) (arrivals : PacketArrivals) npfp_scheduler) with 100]
  attribute [instance 1001 - 0, li_instance] npfp_t_simplify_goal_val_inst_generated

  /- Definition of type [fd_t]. -/
  def fd_t_rec : (fd_sched × PacketArrivals → RefinedType GF) → (fd_sched × PacketArrivals → RefinedType GF) := (fun _self patt__ =>
    let fd_scheduler := patt__.1;
    let arrivals := patt__.2;
    (
      struct struct_fd_scheduler [
        (array_p (i32) (fd_scheduler.input_channels at_type (int i32)) (16)) ,
        ((fd_scheduler.input_channels.length) @@ (int (u64))) ,
        ((fd_scheduler.sched_state) @@ (npfp_t (arrivals)))
      ]
    )
  )
  hint_opaque fd_t_rec : typeclass_instances

  @[li_instance] instance fd_t_rec_le : TypeMono (GF := GF) fd_t_rec := by solve_type_proper

  def fd_t (arrivals : PacketArrivals) : RType GF (fd_sched) := {
    rty r__ := fd_t_rec (type_fixpoint fd_t_rec) (r__, arrivals)
  }

  rc_omit_unused [GlobalG GF] in
  theorem fd_t_unfold (arrivals : PacketArrivals) (fd_scheduler : fd_sched):
    TypeEquiv (GF := GF) (fd_scheduler @@ fd_t arrivals) (
      (
        struct struct_fd_scheduler [
          (array_p (i32) (fd_scheduler.input_channels at_type (int i32)) (16)) ,
          ((fd_scheduler.input_channels.length) @@ (int (u64))) ,
          ((fd_scheduler.sched_state) @@ (npfp_t (arrivals)))
        ]
      )
    )
  := by apply (type_fixpoint_unfold2 fd_t_rec (fd_scheduler, arrivals))

  @[reducible] def fd_t_simplify_hyp_place_inst_generated (arrivals : PacketArrivals) (fd_scheduler : fd_sched) :=
    [instance simplify_hyp_place_eq _ _ (fd_t_unfold (GF := GF) (arrivals : PacketArrivals) fd_scheduler) with 100]
  attribute [instance 1001 - 0, li_instance] fd_t_simplify_hyp_place_inst_generated
  @[reducible] def fd_t_simplify_goal_place_inst_generated (arrivals : PacketArrivals) (fd_scheduler : fd_sched) :=
    [instance simplify_goal_place_eq _ _ (fd_t_unfold (GF := GF) (arrivals : PacketArrivals) fd_scheduler) with 100]
  attribute [instance 1001 - 0, li_instance] fd_t_simplify_goal_place_inst_generated

  @[reducible] def fd_t_simplify_hyp_val_inst_generated (arrivals : PacketArrivals) (fd_scheduler : fd_sched) :=
    [instance simplify_hyp_val_eq _ _ (fd_t_unfold (GF := GF) (arrivals : PacketArrivals) fd_scheduler) with 100]
  attribute [instance 1001 - 0, li_instance] fd_t_simplify_hyp_val_inst_generated
  @[reducible] def fd_t_simplify_goal_val_inst_generated (arrivals : PacketArrivals) (fd_scheduler : fd_sched) :=
    [instance simplify_goal_val_eq _ _ (fd_t_unfold (GF := GF) (arrivals : PacketArrivals) fd_scheduler) with 100]
  attribute [instance 1001 - 0, li_instance] fd_t_simplify_goal_val_inst_generated

  /- Specifications for function [__builtin_errno]. -/
  -- upstream's name carries `__`; the style name check is off for this declaration only
  set_option linter.iris.style.nameCheck false in
  def type_of___builtin_errno  (model : (SchedulerModel GF)) : Int → FnParams GF :=
    fn(∀ n : Int; (model.isErrno n))
      → ∃ () : Unit, (ty_of_rty (&own (n @@ (int (i32))))); (model.isErrno n)

  /- Specifications for function [fcntl]. -/
  def type_of_fcntl : Unit → FnParams GF :=
    fn(∀ () : Unit; (ty_of_rty (int (i32))), ((F_SETFL) @@ (int (i32))), ((O_NONBLOCK) @@ (int (i32))); True)
      → ∃ () : Unit, ((0) @@ (int (i32))); True

  /- Function [poll] has been skipped. -/

  /- Specifications for function [read]. -/
  def type_of_read  (model : (SchedulerModel GF))  (arrivals : PacketArrivals) : (List Int) × Int × loc × Nat × Int → FnParams GF :=
    fn(∀ (_data, fd, l, t1, errno) : (List Int) × Int × loc × Nat × Int; (fd @@ (int (i32))), (l @@ (&own (uninit (mk_array_layout u8 (Int.toNat max_msg_len))))), (max_msg_len @@ (int (size_t))); (model.currReadIndex t1) ∗ (model.isErrno errno))
      → ∃ (n, pckt) : Int × PacketID, ((read_result arrivals fd t1 pckt) @@ (int (i64))); ⌜pckt = ⟨fd, t1⟩⌝ ∗ ⌜if (arrivals.packetArrivals fd t1).isSome then True else n = EWOULDBLOCK⌝ ∗ (model.isErrno n) ∗ (l ◁ₗ (array_p (u8) (get_packet_data arrivals pckt at_type (int u8)) (Int.toNat max_msg_len))) ∗ (model.currReadIndex (t1 + 1))

  /- Specifications for function [message_identify_type]. -/
  def type_of_message_identify_type  (model : (SchedulerModel GF))  (arrivals : PacketArrivals) : message_data × loc → FnParams GF :=
    fn(∀ (msg, q) : message_data × loc; (q @@ (&own (struct (struct_message) [ uninit (u8) , (msg.m_length) @@ (int (u64)) , uninit (void*) , array_p (u8) ((get_packet_data arrivals msg.m_id) at_type int u8) (Int.toNat max_msg_len) ]))); True)
      → ∃ () : Unit, ((model.identifyType msg.m_id) @@ (int (u8))); (q ◁ₗ (struct (struct_message) [ uninit (u8) , (msg.m_length) @@ (int (u64)) , uninit (void*) , array_p (u8) (get_packet_data arrivals msg.m_id at_type (int u8)) (Int.toNat max_msg_len) ]))

  /- Specifications for function [message_queue_add]. -/
  def type_of_message_queue_add  (arrivals : PacketArrivals) : (List message_data) × message_data × loc → FnParams GF :=
    fn(∀ (data, msg, q) : (List message_data) × message_data × loc; (q @@ (&own (data @@ (message_queue (arrivals))))), (ty_of_rty (&own (malloced (ly_size struct_message) (msg @@ (message (arrivals) (uninit (void*))))))); True)
      → ∃ () : Unit, (void); (q ◁ₗ ((data ++ [msg]) @@ (message_queue (arrivals))))

  /- Specifications for function [message_queue_empty]. -/
  def type_of_message_queue_empty  (arrivals : PacketArrivals) : (List message_data) × loc → FnParams GF :=
    fn(∀ (data, q) : (List message_data) × loc; (q @@ (&own (data @@ (message_queue (arrivals))))); True)
      → ∃ () : Unit, ((decide (data = [])) @@ (boolean (i32))); (q ◁ₗ (data @@ (message_queue (arrivals))))

  /- Specifications for function [message_queue_remove]. -/
  def type_of_message_queue_remove  (arrivals : PacketArrivals) : (List message_data) × loc → FnParams GF :=
    fn(∀ (data, q) : (List message_data) × loc; (q @@ (&own (data @@ (message_queue (arrivals))))); ⌜data ≠ []⌝)
      → ∃ () : Unit, ((data.head?) @@ (optionalO (fun msg1 =>
        ty_of_rty (&own (malloced (ly_size struct_message) (msg1 @@ (message (arrivals) (uninit (void*))))))
      ) null)); (q ◁ₗ ((data.tail) @@ (message_queue (arrivals))))

  /- The specification of [__builtin_ffsll] is the library's (RefinedC.Typing.BuiltinsSpecs), which callers
     are checked against. This source's annotations for it must denote that specification: checked here. -/
  example : (RefinedC.Typing.BuiltinsSpecs.type_of___builtin_ffsll : Int → FnParams GF) = (
    fn(∀ x : Int; (x @@ (int (u64))); True)
      → ∃ () : Unit, ((Z_least_significant_one x + 1) @@ (int (i32))); True) := rfl

  /- Specifications for function [prio_level_init]. -/
  def type_of_prio_level_init : loc → FnParams GF :=
    fn(∀ p : loc; (p @@ (&own (uninit (struct_prio_bitmap)))); True)
      → ∃ () : Unit, (void); (p ◁ₗ ((empty_prio_bitmap) @@ (prio_bitmap_t)))

  /- Specifications for function [highest_pending_priority]. -/
  def type_of_highest_pending_priority : loc × (List Bool) → FnParams GF :=
    fn(∀ (p, bm) : loc × (List Bool); (p @@ (&own (bm @@ (prio_bitmap_t)))); ⌜bm.length = Int.toNat num_priorities⌝)
      → ∃ () : Unit, ((find_highest_prio bm) @@ (int (i32))); (p ◁ₗ (bm @@ (prio_bitmap_t)))

  /- Specifications for function [priority_search_none_found]. -/
  def type_of_priority_search_none_found : Int → FnParams GF :=
    fn(∀ res : Int; (res @@ (int (i32))); True)
      → ∃ () : Unit, ((decide (res < 0)) @@ (boolean (i32))); True

  /- Specifications for function [priority_level_set]. -/
  def type_of_priority_level_set : loc × Int × (List Bool) → FnParams GF :=
    fn(∀ (p, priority, bm) : loc × Int × (List Bool); (p @@ (&own (bm @@ (prio_bitmap_t)))), (priority @@ (int (u8))); ⌜priority < num_priorities⌝ ∗ ⌜0 ≤ priority⌝)
      → ∃ () : Unit, (void); (p ◁ₗ ((<[Int.toNat priority := true]> bm) @@ (prio_bitmap_t)))

  /- Specifications for function [priority_level_clear]. -/
  def type_of_priority_level_clear : loc × Int × (List Bool) → FnParams GF :=
    fn(∀ (p, priority, bm) : loc × Int × (List Bool); (p @@ (&own (bm @@ (prio_bitmap_t)))), (priority @@ (int (u8))); ⌜priority < num_priorities⌝ ∗ ⌜0 ≤ priority⌝)
      → ∃ () : Unit, (void); (p ◁ₗ ((<[Int.toNat priority := false]> bm) @@ (prio_bitmap_t)))

  /- Specifications for function [npfp_enqueue]. -/
  def type_of_npfp_enqueue  (model : (SchedulerModel GF))  (arrivals : PacketArrivals) : Int × loc × loc × npfp_sched × PacketID → FnParams GF :=
    fn(∀ (m_len, l1, l2, sched_state, id) : Int × loc × loc × npfp_sched × PacketID; (l1 @@ (&own (sched_state @@ (npfp_t (arrivals))))), (l2 @@ (&own (malloced (ly_size struct_message) (struct (struct_message) [ uninit (u8) , m_len @@ (int (u64)) , uninit (void*) , array_p (u8) (get_packet_data arrivals id at_type (int u8)) (Int.toNat max_msg_len) ])))); True)
      → ∃ () : Unit, (void); (l1 ◁ₗ ((npfp_enqueue_func model.identifyType sched_state ⟨model.identifyType id, m_len, id⟩) @@ (npfp_t (arrivals))))

  /- Specifications for function [npfp_dequeue]. -/
  def type_of_npfp_dequeue  (arrivals : PacketArrivals) : loc × npfp_sched → FnParams GF :=
    fn(∀ (l1, sched_state) : loc × npfp_sched; (l1 @@ (&own (sched_state @@ (npfp_t (arrivals))))); True)
      → ∃ () : Unit, ((get_highest_prio_msg sched_state) @@ (optionalO (fun msg =>
        ty_of_rty (&own (malloced (ly_size struct_message) (msg @@ (message (arrivals) (uninit (void*))))))
      ) null)); (l1 ◁ₗ ((npfp_dequeue_func sched_state) @@ (npfp_t (arrivals))))

  /- Function [npfp_dispatch] has been skipped. -/

  /- Specifications for function [fds_init]. -/
  def type_of_fds_init  (arrivals : PacketArrivals) : fd_sched × loc → FnParams GF :=
    fn(∀ (_fds_refn, p) : fd_sched × loc; (p @@ (&own (struct (struct_fd_scheduler) [ uninit (mk_array_layout i32 16) , uninit (u64) , uninit (struct_npfp_scheduler) ]))); True)
      → ∃ () : Unit, (void); (p ◁ₗ (((⟨[], initialize_scheduler⟩ : fd_sched)) @@ (fd_t (arrivals))))

  /- Specifications for function [fds_add_channel]. -/
  def type_of_fds_add_channel  (arrivals : PacketArrivals) : fd_sched × loc × Int → FnParams GF :=
    fn(∀ (fd_state, p, fd) : fd_sched × loc × Int; (p @@ (&own (fd_state @@ (fd_t (arrivals))))), (fd @@ (int (i32))); ⌜fd_state.input_channels.length < 16⌝)
      → ∃ () : Unit, ((0) @@ (int (i32))); (p ◁ₗ (((fds_add_channel_func fd_state fd)) @@ (fd_t (arrivals))))

  /- Specifications for function [fds_set_callback]. -/
  def type_of_fds_set_callback  (arrivals : PacketArrivals) : fd_sched × Nat × Nat × loc → FnParams GF :=
    fn(∀ (fds, msg_type, prio, p) : fd_sched × Nat × Nat × loc; (p @@ (&own (fds @@ (fd_t (arrivals))))), (msg_type @@ (int (u8))), (ty_of_rty (function_ptr (fn(∀ (msg, _q) : message_data × loc; ty_of_rty (&own (msg @@ message arrivals (uninit void_ptr))); True) → ∃ () : Unit, ty_of_rty (int i32); True))), (prio @@ (int (u8))); ⌜msg_type < num_msg_types⌝ ∗ ⌜prio < num_priorities⌝)
      → ∃ () : Unit, (void); (p ◁ₗ (((fds_set_callback_func fds msg_type prio)) @@ (fd_t (arrivals))))

  /- Function [fds_run] has been skipped. -/

  /- Specifications for function [safe_exit]. -/
  def type_of_safe_exit : Unit → FnParams GF :=
    fn(∀ () : Unit; True) → ∃ () : Unit, (void); ⌜False⌝

  /- Specifications for function [malloc]. -/
  def type_of_malloc : Int → FnParams GF :=
    fn(∀ n : Int; (n @@ (int (size_t))); True)
      → ∃ () : Unit, (ty_of_rty (optionalO (fun _ : Unit =>
        ty_of_rty (&own (malloced (n) (uninit (ly_max_align n.toNat))))
      ) (null))); True

  /- Specifications for function [free]. -/
  def type_of_free : Int → FnParams GF :=
    fn(∀ n : Int; (ty_of_rty (&own (malloced_early (n) (uninit (ly_max_align n.toNat))))); True)
      → ∃ () : Unit, (void); True

  /- Specifications for function [xmalloc]. -/
  def type_of_xmalloc : Int → FnParams GF :=
    fn(∀ n : Int; (n @@ (int (size_t))); True)
      → ∃ () : Unit, (ty_of_rty (&own (malloced (n) (uninit (ly_max_align n.toNat))))); True

  /- Specifications for function [nop_callback]. -/
  def type_of_nop_callback  (arrivals : PacketArrivals) : message_data × loc → FnParams GF :=
    fn(∀ (msg, _q) : message_data × loc; (ty_of_rty (&own (msg @@ (message (arrivals) (uninit (void*)))))); True)
      → ∃ () : Unit, (ty_of_rty (int (i32))); True

  /- Specifications for function [receive_one_message]. -/
  def type_of_receive_one_message  (model : (SchedulerModel GF))  (arrivals : PacketArrivals) : fd_sched × loc × Int × Nat × Int → FnParams GF :=
    fn(∀ (fd_state, p1, fd, t1, errno) : fd_sched × loc × Int × Nat × Int; (p1 @@ (&own (fd_state @@ (fd_t (arrivals))))), (fd @@ (int (i32))); (model.currReadIndex t1) ∗ (model.isErrno errno))
      → ∃ n : Int, ((receive_status (arrivals.packetArrivals fd t1).isSome) @@ (int (i32))); (model.currReadIndex (t1 + 1)) ∗ (p1 ◁ₗ ((receive_one_message_func model.identifyType arrivals t1 fd fd_state) @@ (fd_t (arrivals)))) ∗ (model.isErrno n) ∗ ⌜if (arrivals.packetArrivals fd t1).isSome then True else n = 80⌝

  /- Specifications for function [receive_messages]. -/
  def type_of_receive_messages  (model : (SchedulerModel GF))  (arrivals : PacketArrivals) : fd_sched × loc × Int × Nat × Int → FnParams GF :=
    fn(∀ (fd_state, p1, fd, t1, errno) : fd_sched × loc × Int × Nat × Int; (p1 @@ (&own (fd_state @@ (fd_t (arrivals))))), (fd @@ (int (i32))); (model.currReadIndex t1) ∗ (model.isErrno errno))
      → ∃ (m, flag, errno) : Nat × Int × Int, (flag @@ (int (i32))); (model.currReadIndex (t1 + (m + 1))) ∗ (model.isErrno errno) ∗ ⌜fd_has_n_msgs arrivals fd m t1⌝ ∗ ⌜flag = bool_to_Z (decide (m ≠ 0))⌝ ∗ (p1 ◁ₗ ((receive_n_messages_func model.identifyType arrivals t1 fd fd_state (m + 1)) @@ (fd_t (arrivals))))

  /- Specifications for function [check_channels]. -/
  def type_of_check_channels  (model : (SchedulerModel GF))  (arrivals : PacketArrivals) : fd_sched × loc × Nat × Int → FnParams GF :=
    fn(∀ (fd_state, p1, t1, errno) : fd_sched × loc × Nat × Int; (p1 @@ (&own (fd_state @@ (fd_t (arrivals))))); (model.currReadIndex t1) ∗ (model.isErrno errno))
      → ∃ (ns, flag, errno) : (List Nat) × Int × Int, (flag @@ (int (i32))); (model.currReadIndex (t1 + num_reads_for_ns ns)) ∗ (model.isErrno errno) ∗ ⌜flag = bool_to_Z (ns.any (· != 0))⌝ ∗ (p1 ◁ₗ ((check_n_channels_func model.identifyType arrivals t1 fd_state (fd_state.input_channels.length) ns) @@ (fd_t (arrivals)))) ∗ ⌜fds_have_n_msgs arrivals (fd_state.input_channels) ns t1⌝

  /- Specifications for function [check_channels_until_empty]. -/
  def type_of_check_channels_until_empty  (model : (SchedulerModel GF))  (arrivals : PacketArrivals) : fd_sched × loc × Nat × Int → FnParams GF :=
    fn(∀ (fd_state, p1, t1, errno) : fd_sched × loc × Nat × Int; (p1 @@ (&own (fd_state @@ (fd_t (arrivals))))); (model.currReadIndex t1) ∗ (model.isErrno errno))
      → ∃ ns_list : (List (List Nat)), ((0) @@ (int (i32))); (model.currReadIndex (t1 + num_reads_for_ns_list ns_list)) ∗ (p1 ◁ₗ ((check_channels_until_empty_func model.identifyType arrivals t1 fd_state ns_list) @@ (fd_t (arrivals)))) ∗ ⌜fds_have_ns_list_msgs_done arrivals (fd_state.input_channels) ns_list t1⌝
end spec

hint_opaque message_rec : typeclass_instances
hint_opaque message : typeclass_instances
hint_opaque message_queue_rec : typeclass_instances
hint_opaque message_queue : typeclass_instances
hint_opaque prio_bitmap_t_rec : typeclass_instances
hint_opaque prio_bitmap_t : typeclass_instances
hint_opaque callback_t_rec : typeclass_instances
hint_opaque callback_t : typeclass_instances
hint_opaque npfp_t_rec : typeclass_instances
hint_opaque npfp_t : typeclass_instances
hint_opaque fd_t_rec : typeclass_instances
hint_opaque fd_t : typeclass_instances
end RefinedCExamples.examples.scheduler.src.fdsched.generated_spec
