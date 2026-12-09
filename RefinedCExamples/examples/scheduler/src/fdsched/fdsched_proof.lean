import RefinedCExamples.examples.scheduler.src.fdsched.priority_proof
import RefinedCExamples.examples.scheduler.src.fdsched.scheduler_addition

/-! Proofs for the scheduler's configuration and receive loops, following
RefinedC 2e89846b, `scheduler/src/proofs/fdsched/fdsched_extra.v`.
The read-count witness rules and the append lemmas for completed and
in-progress rounds port upstream's list arguments. `round_snoc` uses the
current state's channel count directly. Its equation holds for arbitrary
rounds, independently of upstream's hypotheses about their read histories.

The single-read transition, Boolean flag facts and round-recording lemmas
adapt those results to the conditionals in generated Lean proofs. -/
namespace RefinedCExamples.examples.scheduler.src.fdsched.fdsched_proof
open RefinedC.Caesium RefinedC.Lithium
open RefinedCExamples.examples.scheduler.src.fdsched
open basic_definitions fdsched_extra

/-- Storing one element extends the initialized prefix, preserving every other cell. -/
theorem append_to_initialized_prefix {α β : Type} (f : α → β) (xs : List α) (x : α)
    (empty : β) (n : Nat) (h : xs.length < n) :
    list_subequiv [xs.length] (xs.map f ++ List.replicate (n - xs.length) empty)
      ((xs ++ [x]).map f ++ List.replicate (n - (xs.length + 1)) empty) := by
  have hn : n - xs.length = (n - (xs.length + 1)) + 1 := by omega
  rw [hn, List.replicate_succ, List.map_append, List.append_assoc]
  apply (list_subequiv_split _ _ _ (by simp)).mpr
  simp [List.drop_append]

-- fdsched_extra.v: a read puts the same type back into the array. Preserve
-- the original refinement before inferring the state argument of a callee.
open RefinedC.Iris RefinedC.Typing Iris Iris.BI
section
variable {GF : BundledGFunctors} [TypeG GF]

theorem subsume_array_insert_id {A : Type} (M : LiModal GF) (l : loc) (ly : layout)
    (ty : RefinedType GF) (xs : List (RefinedType GF)) (ys : A → List (RefinedType GF))
    (i : Nat) (β : OwnState) [h : CanSolve (xs[i]? = some ty)] (G : A → IProp GF) :
    subsume ((array ly (xs.set i ty)).ty_own β l) M (fun x => (array ly (ys x)).ty_own β l) G :-
      x ← ((array ly xs).ty_own β l) :‖M‖> (fun x => (array ly (ys x)).ty_own β l);
      return G x := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp h.can_solve_proof
  rw [List.set_getElem_self hi]
  exact .rfl

@[reducible] def subsume_array_insert_id_inst := [instance subsume_array_insert_id]
attribute [instance 1001, li_instance] subsume_array_insert_id_inst

-- Install the Lean initialization rules with upstream's read rule in the
-- proof-only module imported by this translation unit.
@[reducible] def subsume_array_shadowed_write_inst := [instance scheduler_addition.subsume_array_shadowed_write]
attribute [instance 1002, li_instance] subsume_array_shadowed_write_inst

@[reducible] def subsume_empty_prefix_inst := [instance scheduler_addition.subsume_empty_prefix]
attribute [instance 1001, li_instance] subsume_empty_prefix_inst

end

-- Upstream's arithmetic and read-count witness rules. A sufficient equality
-- selects one valid history even when other histories have the same total.
@[li_instance] instance simpl_plus_eq_l (x y z w : Nat) :
    SimplBoth (x + y + z = x + w) (y + z = w) :=
  fun _ => ⟨show (x + y + z = x + w) ↔ (y + z = w) from by omega⟩

@[li_instance] instance (priority := 1001 - 5) simpl_plus_eq_l_sym (x y z w : Nat) :
    SimplBoth (x + w = x + y + z) (y + z = w) := simpl_both_sym Eq (simpl_plus_eq_l x y z w)

@[li_instance] instance simpl_add_zero (x y : Nat) : SimplAnd (x = x + y) (y = 0) :=
  ⟨show (x = x + y) ↔ (y = 0) from by omega⟩

@[li_instance] instance simpl_reads_nil (ns : List Nat) :
    SimplAnd (num_reads_for_ns ns = 0) (ns = []) :=
  ⟨by cases ns <;> simp [num_reads_for_ns]⟩

@[li_instance] instance (priority := 996) simpl_reads_nil_sym (ns : List Nat) :
    SimplAnd (0 = num_reads_for_ns ns) (ns = []) :=
  simpl_and_impl_sym Eq (simpl_reads_nil ns)

@[li_instance] instance simpl_reads_append (ns ns' : List Nat) (n : Nat) :
    SimplAndUnsafe (num_reads_for_ns ns + (n + 1) = num_reads_for_ns ns') (ns' = ns ++ [n]) :=
  ⟨by rintro rfl; simp [num_reads_for_ns]; omega⟩

/-- Count the final unsuccessful probe as one more read of this descriptor. -/
@[li_instance] instance simpl_reads_next (t : Nat) (ns ns' : List Nat) (n : Nat) :
    SimplAndUnsafe (t + num_reads_for_ns ns + n + 1 = t + num_reads_for_ns ns') (ns' = ns ++ [n]) :=
  ⟨by rintro rfl; simp [num_reads_for_ns]; omega⟩

@[li_instance] instance simpl_round_singleton (t : Nat) (ns : List Nat) (hs : List (List Nat)) :
    SimplAndUnsafe (t + num_reads_for_ns ns = t + num_reads_for_ns_list hs) (hs = [ns]) :=
  ⟨by rintro rfl; simp [num_reads_for_ns_list]⟩

@[li_instance] instance simpl_round_append (ns : List Nat) (hs hs' : List (List Nat)) :
    SimplAndUnsafe (num_reads_for_ns_list hs + num_reads_for_ns ns = num_reads_for_ns_list hs')
      (hs' = hs ++ [ns]) :=
  ⟨by rintro rfl; simp [num_reads_for_ns_list]⟩

theorem receive_n_channels (classify : scheduler_interface.PacketID → Nat)
    (a : PacketArrivals) (t : Nat) (fd : Int) (s : fd_sched) (n : Nat) :
    (receive_n_messages_func classify a t fd s n).input_channels = s.input_channels := by
  induction n with
  | zero => simp [receive_n_messages_func]
  | succ n ih => simpa only [receive_n_messages_func, receive_one_message_func] using ih

private theorem check_channels_inputs' (c : scheduler_interface.PacketID → Nat)
    (a : PacketArrivals) (t : Nat) (s : fd_sched) (fds : List Int) (ns : List Nat) :
    (check_n_channels_func' c a t s fds ns).input_channels = s.input_channels := by
  induction fds generalizing t s ns with
  | nil => cases ns <;> rfl
  | cons fd fds ih =>
    cases ns with
    | nil => rfl
    | cons n ns => exact (ih _ _ _).trans (receive_n_channels c a t fd s n)

theorem check_channels_inputs (c : scheduler_interface.PacketID → Nat)
    (a : PacketArrivals) (t : Nat) (s : fd_sched) (i : Nat) (ns : List Nat) :
    (check_n_channels_func c a t s i ns).input_channels = s.input_channels := by
  simpa only [check_n_channels_func] using check_channels_inputs' c a t s (s.input_channels.take i) ns

theorem check_rounds_inputs (c : scheduler_interface.PacketID → Nat)
    (a : PacketArrivals) (t : Nat) (s : fd_sched) (rounds : List (List Nat)) :
    (check_channels_until_empty_func c a t s rounds).input_channels = s.input_channels := by
  induction rounds generalizing s t with
  | nil => rfl
  | cons ns rest ih => exact (ih _ _).trans (check_channels_inputs c a t s _ ns)

-- The proofs inspect the lengths and entries symbolically, including for a
-- complete 256-entry table.
open scheduler_extra priority_extra

theorem initial_callbacks_length (n : Nat) : (initial_callbacks n).length = n := by simp [initial_callbacks]
theorem initial_queues_length (n : Nat) : (initial_queues n).length = n := by simp [initial_queues]
theorem initial_callbacks_zero : initial_callbacks 0 = [] := by rw [initial_callbacks]; rfl
theorem initial_queues_zero : initial_queues 0 = [] := by rw [initial_queues]; rfl

theorem initial_callbacks_lookup (n i : Nat) (h : i < n) : (initial_callbacks n)[i]? = some 0 := by
  simp [initial_callbacks, h]

theorem initial_queues_lookup (n i : Nat) (h : i < n) : (initial_queues n)[i]? = some [] := by
  simp [initial_queues, h]

/-- Every initialized FIFO contains the empty list. The total lookup's
default is also the empty list. Array typing checks bounds independently. -/
theorem initial_queues_at (n i : Nat) : (initial_queues n)[i]! = [] := by
  by_cases h : i < n
  · exact List.getElem!_of_getElem? (initial_queues_lookup n i h)
  · rw [getElem!_neg _ _ (by simpa only [initial_queues_length] using h)]
    rfl

hint_rewrite initial_queues_at : lithium_rewrite
hint_rewrite initial_callbacks_length initial_queues_length initial_callbacks_zero initial_queues_zero : lithium_rewrite
hint_rewrite using fast_done initial_callbacks_lookup initial_queues_lookup : lithium_rewrite

private theorem lengths_of_channel_reads {a : PacketArrivals} {fds : List Int} {ns : List Nat}
    {t : Nat} (h : fds_have_n_msgs a fds ns t) : ns.length = fds.length := by
  induction fds generalizing ns t with
  | nil => cases ns <;> simp_all [fds_have_n_msgs]
  | cons fd fds ih =>
    cases ns with
    | nil => exact False.elim h
    | cons n ns => exact congrArg Nat.succ (ih h.2)

theorem next_channel_reads {a : PacketArrivals} {fds : List Int} {ns : List Nat}
    {fd : Int} {t n : Nat} (prev : fds_have_n_msgs a fds ns t)
    (last : fd_has_n_msgs a fd n (t + num_reads_for_ns ns)) :
    fds_have_n_msgs a (fds ++ [fd]) (ns ++ [n]) t := by
  induction fds generalizing ns t with
  | nil =>
    cases ns with
    | nil => exact ⟨by simpa [num_reads_for_ns] using last, trivial⟩
    | cons _ _ => exact False.elim prev
  | cons fd fds ih =>
    cases ns with
    | nil => exact False.elim prev
    | cons n ns =>
      refine ⟨prev.1, ih prev.2 ?_⟩
      have he : t + n + 1 + num_reads_for_ns ns = t + num_reads_for_ns (n :: ns) := by
        simp [num_reads_for_ns]
        omega
      simpa only [he] using last

private theorem check_snoc (c : scheduler_interface.PacketID → Nat) (a : PacketArrivals)
    (t : Nat) (s : fd_sched) (fds : List Int) (ns : List Nat) (fd : Int) (n : Nat)
    (hlen : ns.length = fds.length) :
    check_n_channels_func' c a t s (fds ++ [fd]) (ns ++ [n]) =
      receive_n_messages_func c a (t + num_reads_for_ns ns) fd
        (check_n_channels_func' c a t s fds ns) n := by
  induction fds generalizing t s ns with
  | nil =>
    cases ns with
    | nil => simp [check_n_channels_func', num_reads_for_ns]
    | cons _ _ => simp at hlen
  | cons fd fds ih =>
    cases ns with
    | nil => simp at hlen
    | cons n ns =>
      simp only [List.cons_append, check_n_channels_func']
      rw [ih _ _ _ (by simpa using hlen)]
      congr 1
      simp [num_reads_for_ns]
      omega

theorem channel_step {c : scheduler_interface.PacketID → Nat} {a : PacketArrivals}
    {t i n : Nat} {s : fd_sched} {ns : List Nat} {fd : Int}
    (prev : fds_have_n_msgs a (s.input_channels.take i) ns t)
    (lookup : s.input_channels[i]? = some fd) :
    check_n_channels_func c a t s (i+1) (ns ++ [n]) =
      receive_n_messages_func c a (t + num_reads_for_ns ns) fd
        (check_n_channels_func c a t s i ns) n := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp lookup
  unfold check_n_channels_func
  rw [List.take_succ_eq_append_getElem hi]
  exact check_snoc _ _ _ _ _ _ _ _ (lengths_of_channel_reads prev)

theorem read_after_last {c : scheduler_interface.PacketID → Nat} {a : PacketArrivals}
    {t n : Nat} {s : fd_sched} {fd : Int} (h : fd_has_n_msgs a fd n t) :
    receive_n_messages_func c a t fd s (n+1) = receive_n_messages_func c a t fd s n := by
  rw [receive_n_messages_func]
  apply receive_one_message_no_pending
  exact Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp h.2)

theorem round_snoc (c : scheduler_interface.PacketID → Nat)
    (a : PacketArrivals) (t : Nat) (s : fd_sched) (hs : List (List Nat)) (ns : List Nat) :
    check_channels_until_empty_func c a t s (hs ++ [ns]) =
      check_n_channels_func c a (t + num_reads_for_ns_list hs)
        (check_channels_until_empty_func c a t s hs)
        (check_channels_until_empty_func c a t s hs).input_channels.length ns := by
  induction hs generalizing s t with
  | nil => simp [check_channels_until_empty_func, num_reads_for_ns_list]
  | cons h hs ih =>
    simp only [List.cons_append, check_channels_until_empty_func, ih]
    simp [num_reads_for_ns_list, Nat.add_assoc]

theorem history_snoc {a : PacketArrivals} {fds : List Int} {hs : List (List Nat)}
    {ns : List Nat} {t : Nat} (prev : fds_have_ns_list_msgs a fds hs t)
    (last : fds_have_n_msgs a fds ns (t + num_reads_for_ns_list hs))
    (nonempty : ∃ n ∈ ns, n ≠ 0) : fds_have_ns_list_msgs a fds (hs ++ [ns]) t := by
  induction hs generalizing t with
  | nil => exact ⟨nonempty, by simpa [num_reads_for_ns_list] using last, trivial⟩
  | cons h hs ih =>
    exact ⟨prev.1, prev.2.1, ih prev.2.2 (by simpa [num_reads_for_ns_list, Nat.add_assoc] using last)⟩

theorem done_snoc {a : PacketArrivals} {fds : List Int} {hs : List (List Nat)}
    {ns : List Nat} {t : Nat} (prev : fds_have_ns_list_msgs a fds hs t)
    (last : fds_have_n_msgs a fds ns (t + num_reads_for_ns_list hs))
    (empty : ∀ n ∈ ns, n = 0) : fds_have_ns_list_msgs_done a fds (hs ++ [ns]) t := by
  simpa [fds_have_ns_list_msgs_done, List.take_append] using And.intro prev (And.intro last empty)

/-- The next receive-loop state uses the single-read transition at index t + n. -/
theorem receive_step_eq {c : scheduler_interface.PacketID → Nat} {a : PacketArrivals}
    {t n : Nat} {fd : Int} {s : fd_sched} :
    let prev := receive_n_messages_func c a t fd s n
    (if (a.packetArrivals fd (t + n)).isSome then
      ⟨prev.input_channels, scheduler_extra.npfp_enqueue_func c prev.sched_state
        (generate_msg_corresponding_to_packetID a ⟨fd, t + n⟩)⟩ else prev) =
      receive_n_messages_func c a t fd s (n + 1) :=
  (scheduler_addition.receive_eq_if c a (t + n) fd _).symm

theorem first_reads {a : PacketArrivals} {fd : Int} {t : Nat} :
    fd_has_at_least_n_msgs a fd 0 t := by intro i hi; omega

theorem next_read {a : PacketArrivals} {fd : Int} {t i : Nat}
    (prev : fd_has_at_least_n_msgs a fd i t) (hit : (a.packetArrivals fd (t + i)).isSome) :
    fd_has_at_least_n_msgs a fd (i+1) t := by
  intro j hj
  by_cases h : j = i
  · simpa [h] using hit
  · exact prev j (by omega)

theorem bool_flag_nonneg (b : Bool) : (bool_to_Z b < 0) = False := by
  cases b <;> decide

theorem bool_flag_ge_zero (b : Bool) : 0 ≤ bool_to_Z b := by cases b <;> decide

theorem reads_on_original_channels {c : scheduler_interface.PacketID → Nat}
    {a : PacketArrivals} {t t' : Nat} {s : fd_sched} {hs : List (List Nat)} {ns : List Nat}
    (h : fds_have_n_msgs a (check_channels_until_empty_func c a t s hs).input_channels ns t') :
    fds_have_n_msgs a s.input_channels ns t' := by simpa only [check_rounds_inputs] using h

theorem record_round {a : PacketArrivals} {fds : List Int} {t : Nat}
    {ns : List Nat} {hs : List (List Nat)}
    (prev : fds_have_ns_list_msgs a fds hs t)
    (last : fds_have_n_msgs a fds ns (t + num_reads_for_ns_list hs)) :
    if !(ns.any (· != 0)) then fds_have_ns_list_msgs_done a fds (hs ++ [ns]) t
    else fds_have_ns_list_msgs a fds (hs ++ [ns]) t := by
  cases h : ns.any (· != 0) with
  | false => exact done_snoc prev last (by simpa using h)
  | true => exact history_snoc prev last (by simpa using h)

theorem record_first {a : PacketArrivals} {fds : List Int} {t : Nat} {ns : List Nat}
    (last : fds_have_n_msgs a fds ns t) :
    if !(ns.any (· != 0)) then fds_have_ns_list_msgs_done a fds [ns] t
    else fds_have_ns_list_msgs a fds [ns] t := by
  apply record_round (hs := []) trivial
  simpa [num_reads_for_ns_list] using last

theorem unfinished_history {err : Int} {P Q : Prop}
    (h : if decide (err = 0) then P else Q) (he : 0 < err) : Q := by
  simpa [Int.ne_of_gt he] using h

theorem bool_flag_positive (b : Bool) : (0 < bool_to_Z b) = (b = true) := by
  cases b <;> decide

theorem bool_flag_zero (b : Bool) : (bool_to_Z b = 0) = (b = false) := by
  cases b <;> decide

theorem decide_flag_negative (b : Bool) : decide (bool_to_Z b < 0) = false := by cases b <;> decide
theorem decide_flag_positive (b : Bool) : decide (0 < bool_to_Z b) = b := by cases b <;> decide

hint_rewrite decide_flag_negative decide_flag_positive : lithium_rewrite
hint_rewrite bool_flag_nonneg bool_flag_positive bool_flag_zero : lithium_rewrite

-- Normalize the previous read index when closing the receive-loop invariant.
theorem pred_succ (n : Nat) : n + 1 - 1 = n := rfl
hint_rewrite pred_succ : lithium_rewrite

theorem scan_empty (c : scheduler_interface.PacketID → Nat) (a : PacketArrivals) (t : Nat)
    (s : fd_sched) : check_n_channels_func c a t s 0 [] = s := by
  simp [check_n_channels_func, check_n_channels_func']

/-- Extend the per-descriptor read history at the next valid descriptor. -/
theorem scan_reads_next {a : PacketArrivals} {fds : List Int} {i t n : Nat}
    {ns : List Nat} {fd : Int} (prev : fds_have_n_msgs a (fds.take i) ns t)
    (lookup : fds[i]? = some fd) (last : fd_has_n_msgs a fd n (t + num_reads_for_ns ns)) :
    fds_have_n_msgs a (fds.take (i + 1)) (ns ++ [n]) t := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp lookup
  rw [List.take_succ_eq_append_getElem hi]
  exact next_channel_reads prev last

/-- The terminal unsuccessful read preserves the queue state of this descriptor. -/
theorem scan_state_next {c : scheduler_interface.PacketID → Nat} {a : PacketArrivals}
    {t i n : Nat} {s : fd_sched} {ns : List Nat} {fd : Int}
    (prev : fds_have_n_msgs a (s.input_channels.take i) ns t)
    (lookup : s.input_channels[i]? = some fd)
    (last : fd_has_n_msgs a fd n (t + num_reads_for_ns ns)) :
    receive_n_messages_func c a (t + num_reads_for_ns ns) fd
      (check_n_channels_func c a t s i ns) (n + 1) =
        check_n_channels_func c a t s (i + 1) (ns ++ [n]) :=
  (read_after_last last).trans (channel_step prev lookup).symm

theorem flag_after_hit (ns : List Nat) {n : Nat} (hit : n ≠ 0) :
    ((ns ++ [n]).any (· != 0)) = true := by simp [hit]

theorem flag_after_miss (ns : List Nat) {n : Nat} (miss : n = 0) :
    bool_to_Z (ns.any (· != 0)) = bool_to_Z ((ns ++ [n]).any (· != 0)) := by simp [miss]

theorem byte_table_size_eq : byte_table_size = 256 := by unfold byte_table_size; rfl

theorem byte_count_eq : max_int u8 + 1 = 256 := rfl

theorem initialized_fifos : initialize_scheduler.msg_qs = initial_queues byte_table_size := by
  rw [byte_table_size]
  rfl

/-- All entries of a callback prefix have the default priority, including the default for total lookup. -/
theorem initial_callbacks_at (n i : Nat) : (initial_callbacks n)[i]! = 0 := by
  by_cases h : i < n
  · exact List.getElem!_of_getElem? (initial_callbacks_lookup n i h)
  · rw [getElem!_neg _ _ (by simpa only [initial_callbacks_length] using h)]
    rfl

/-- Writing the next cell extends a uniform prefix and changes no other cell. -/
theorem uniform_prefix_step {α : Type} (x empty : α) (i : Int) (n : Nat)
    (lo : 0 ≤ i) (hi : i < (n : Int)) :
    list_subequiv [i.toNat] (List.replicate i.toNat x ++ List.replicate (n - i.toNat) empty)
      (List.replicate (i + 1).toNat x ++ List.replicate (n - (i + 1).toNat) empty) := by
  rw [show (i + 1).toNat = i.toNat + 1 by omega]
  exact priority_proof.clearing_step x empty n i.toNat (by omega)

theorem uniform_prefix_done {α : Type} (x empty : α) (i n : Nat) (full : i = n) :
    List.replicate i x ++ List.replicate (n - i) empty = List.replicate n x := by
  simp [full]

end RefinedCExamples.examples.scheduler.src.fdsched.fdsched_proof
