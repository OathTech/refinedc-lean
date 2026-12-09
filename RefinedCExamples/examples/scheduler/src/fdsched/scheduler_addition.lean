import RefinedCExamples.examples.scheduler.src.fdsched.fdsched_extra

/-! Lean-side normal forms for the two outcomes of the read contract.
Upstream destructs packet availability in its receive proof. Here the sign of
the returned count selects the same cases through the normal Lithium rewrite
set. Keeping the read value folded during typing also avoids expanding the
packet buffer to 4079 cells. The two initialization rules below normalize
array ownership before the ordinary array rule runs. -/
namespace RefinedCExamples.examples.scheduler.src.fdsched.scheduler_addition
open RefinedC.Caesium RefinedC.Lithium
open RefinedCExamples.examples.scheduler.src.fdsched
open scheduler_interface basic_definitions fdsched_extra

theorem layout_size_nonneg (ly : RefinedC.Caesium.layout) : (0 ≤ ly.ly_size) = True :=
  eq_true (Nat.zero_le _)

theorem int_layout_wf (it : int_type) : layout_wf (it_layout it) = True :=
  eq_true (Int.dvd_refl _)

hint_rewrite int_layout_wf layout_size_nonneg : lithium_rewrite

theorem status_eq_zero (b : Bool) : (receive_status b = 0) = (b = true) := by cases b <;> decide
theorem zero_eq_status (b : Bool) : (0 = receive_status b) = (b = true) := by cases b <;> decide
theorem status_in_range (b : Bool) : (receive_status b ∈ i32) = True := by cases b <;> decide
theorem status_of_present {b : Bool} (hb : b = true) : receive_status b = 0 := by rw [hb]; rfl
theorem status_of_absent {b : Bool} (hb : b = false) : receive_status b = -1 := by rw [hb]; rfl

hint_rewrite status_eq_zero zero_eq_status status_in_range : lithium_rewrite
hint_rewrite using fast_done status_of_present status_of_absent : lithium_rewrite

theorem read_result_in_range (a : PacketArrivals) (fd : Int) (t : Nat) (p : PacketID) :
    (read_result a fd t p ∈ i32) = True := eq_true <| by
  unfold read_result
  split
  · exact ⟨Int.le_trans (by decide : min_int i32 ≤ 0) (Int.natCast_nonneg _),
      packet_data_len a p⟩
  · decide

hint_rewrite read_result_in_range : lithium_rewrite

theorem no_packet_of_read_neg {a : PacketArrivals} {fd : Int} {t : Nat}
    (h : read_result a fd t ⟨fd, t⟩ < 0) : a.packetArrivals fd t = none := by
  cases he : a.packetArrivals fd t with
  | none => rfl
  | some bytes =>
    simp [read_result, he] at h
    omega

theorem no_data_of_read_neg {a : PacketArrivals} {p : PacketID}
    (h : read_result a p.fd p.readIndex p < 0) : get_packet_data a p = [] :=
  get_packet_data_no_pending _ _ (no_packet_of_read_neg h)

theorem has_packet_of_read_nonneg {a : PacketArrivals} {fd : Int} {t : Nat}
    (h : ¬ read_result a fd t ⟨fd, t⟩ < 0) : (a.packetArrivals fd t).isSome = true := by
  cases he : a.packetArrivals fd t with
  | none => simp [read_result, he] at h
  | some _ => rfl

theorem read_of_neg {a : PacketArrivals} {fd : Int} {t : Nat}
    (h : read_result a fd t ⟨fd, t⟩ < 0) : read_result a fd t ⟨fd, t⟩ = -1 := by
  simp [read_result, no_packet_of_read_neg h]

theorem read_of_nonneg {a : PacketArrivals} {fd : Int} {t : Nat}
    (h : ¬ read_result a fd t ⟨fd, t⟩ < 0) :
    read_result a fd t ⟨fd, t⟩ = (get_packet_data a ⟨fd, t⟩).length := by
  simp [read_result, has_packet_of_read_nonneg h]

theorem receive_eq_if (classify : PacketID → Nat) (a : PacketArrivals)
    (t : Nat) (fd : Int) (s : fd_sched) :
    receive_one_message_func classify a t fd s =
      if (a.packetArrivals fd t).isSome then
        ⟨s.input_channels, scheduler_extra.npfp_enqueue_func classify s.sched_state
          (generate_msg_corresponding_to_packetID a ⟨fd, t⟩)⟩
      else s := by
  cases h : a.packetArrivals fd t <;> simp [receive_one_message_func, add_pending_msg_to_scheduler, h]

theorem packet_length_in_size_t (a : PacketArrivals) (p : PacketID) :
    (((get_packet_data a p).length : Int) ∈ size_t) = True :=
  eq_true ⟨Int.natCast_nonneg _, Int.le_trans (packet_data_len a p) (by decide)⟩

hint_rewrite packet_length_in_size_t : lithium_rewrite
hint_rewrite using fast_done no_data_of_read_neg no_packet_of_read_neg has_packet_of_read_nonneg
    read_of_neg read_of_nonneg : lithium_rewrite
hint_rewrite receive_eq_if : lithium_rewrite

open scheduler_extra priority_extra

theorem add_channel_inputs (s : fd_sched) (fd : Int) :
    (fds_add_channel_func s fd).input_channels = s.input_channels ++ [fd] := rfl

theorem add_channel_scheduler (s : fd_sched) (fd : Int) :
    (fds_add_channel_func s fd).sched_state = s.sched_state := rfl

hint_rewrite add_channel_inputs add_channel_scheduler : lithium_rewrite

-- Lithium's rewrite database consumes equations. Both range checks follow from
-- the same first-set-bit bound and num_priorities = max_int u8 + 1.
theorem priority_lt_count (s : npfp_sched) :
    (find_highest_prio (create_bitmap s.msg_qs) < num_priorities) = True :=
  eq_true (find_highest_prio_bounded s)

theorem priority_le_byte_max (s : npfp_sched) :
    (find_highest_prio (create_bitmap s.msg_qs) ≤ max_int u8) = True :=
  eq_true (Int.lt_add_one_iff.mp (find_highest_prio_bounded s))

hint_rewrite priority_lt_count priority_le_byte_max npfp_dequeue_callbacks : lithium_rewrite
hint_rewrite using fast_done npfp_dequeue_empty get_highest_prio_msg_none : lithium_rewrite

open RefinedC.Iris RefinedC.Typing Iris Iris.BI
section
variable {GF : BundledGFunctors} [TypeG GF]

/-- The queue initializer writes the same array slot twice. Discard the
overwritten refinement before decomposing the array into individual cells. -/
theorem subsume_array_shadowed_write {A : Type} (M : LiModal GF) (l : loc) (ly : layout)
    (xs : List (RefinedType GF)) (i : Nat) (a b : RefinedType GF)
    (ys : A → List (RefinedType GF)) (β : OwnState) (G : A → IProp GF) :
    subsume ((array ly ((<[i := a]>xs).set i b)).ty_own β l) M
        (fun x => (array ly (ys x)).ty_own β l) G :-
      x ← ((array ly (xs.set i b)).ty_own β l) :‖M‖> (fun x => (array ly (ys x)).ty_own β l);
      return G x := by
  rw [show (<[i := a]>xs).set i b = xs.set i b from List.set_set a]
  exact .rfl


/-- An empty initialized prefix is precisely the ordinary all-uninitialized
array. Use the existing bulk rule, retaining the table size symbolically. -/
theorem subsume_empty_prefix {A : Type} (M : LiModal GF) (l : loc) (β : OwnState)
    (ly src : layout) (xs : List (RefinedType GF)) (n : Nat) [h : CanSolve (xs = [])]
    (T : A → IProp GF) :
    iprop(∃ x, ⌜layout_wf ly⌝ ∗ ⌜src = mk_array_layout ly n⌝ ∗ T x) ⊢
      subsume ((uninit src).ty_own β l) M (fun _ : A => (array_p ly xs n).ty_own β l) T := by
  rw [h.can_solve_proof]
  exact subsume_uninit_array_replicate M l β n src ly T


end

end RefinedCExamples.examples.scheduler.src.fdsched.scheduler_addition
