import RefinedCExamples.examples.scheduler.src.fdsched.message_extra
import RefinedCExamples.examples.scheduler.src.fdsched.priority_extra

/-! RefinedC 2e89846b, scheduler/scheduler_extra.v. -/
namespace RefinedCExamples.examples.scheduler.src.fdsched.scheduler_extra
open RefinedC.Caesium RefinedC.Lithium
open RefinedCExamples.examples.scheduler.src.fdsched
open scheduler_interface message_extra priority_extra

def create_bitmap (qs : List (List message_data)) : List Bool := qs.map (!·.isEmpty)

hint_opaque create_bitmap : typeclass_instances

structure npfp_sched where
  callbacks : List Nat
  msg_qs : List (List message_data)
  callbacks_bounded : callbacks.length = num_msg_types.toNat
  msg_qs_bounded : msg_qs.length = num_priorities.toNat

theorem create_bitmap_length (s : npfp_sched) : (create_bitmap s.msg_qs).length = num_priorities.toNat := by
  simpa [create_bitmap] using s.msg_qs_bounded

hint_rewrite npfp_sched.msg_qs_bounded : lithium_rewrite
hint_rewrite npfp_sched.callbacks_bounded : lithium_rewrite
hint_rewrite create_bitmap_length : lithium_rewrite

/-- Both tables have one slot for each value of the C byte-sized type. -/
@[irreducible] def byte_table_size : Nat := num_msg_types.toNat

/-- Initialized prefixes of the callback and FIFO tables in the two initialization loops. -/
@[irreducible] def initial_callbacks (n : Nat) : List Nat := List.replicate n 0
@[irreducible] def initial_queues (n : Nat) : List (List message_data) := List.replicate n []

def initialize_scheduler : npfp_sched :=
  ⟨initial_callbacks num_msg_types.toNat, initial_queues num_priorities.toNat,
    by simp [initial_callbacks], by simp [initial_queues]⟩

def add_msg_to_q (qs : List (List message_data)) (prio : Nat) (msg : message_data) :=
  qs.set prio (qs[prio]?.getD [] ++ [msg])

def add_msg_to_scheduler (s : npfp_sched) (msg : message_data) (prio : Nat) : npfp_sched :=
  { s with msg_qs := add_msg_to_q s.msg_qs prio msg
           msg_qs_bounded := by simpa [add_msg_to_q] using s.msg_qs_bounded }

def get_priority (s : npfp_sched) (msg : message_data) : Nat :=
  s.callbacks[msg.m_type]?.getD (num_priorities.toNat - 1)

def npfp_enqueue_func (classify : PacketID → Nat) (s : npfp_sched) (msg : message_data) : npfp_sched :=
  add_msg_to_scheduler s (update_msg_type classify msg)
    (get_priority s (update_msg_type classify msg))

def get_highest_prio_level (s : npfp_sched) : Option Nat :=
  (find_highest_prio (create_bitmap s.msg_qs)).toNat?

def get_highest_prio_queue (s : npfp_sched) : List message_data :=
  (get_highest_prio_level s).elim [] (fun i => s.msg_qs[i]?.getD [])

def get_highest_prio_msg (s : npfp_sched) := (get_highest_prio_queue s).head?

def npfp_dequeue_func (s : npfp_sched) : npfp_sched :=
  if find_highest_prio (create_bitmap s.msg_qs) < 0 then s else
    match get_highest_prio_level s with
    | none => s
    | some i => { s with msg_qs := s.msg_qs.set i (s.msg_qs[i]?.getD []).tail
                         msg_qs_bounded := by simpa using s.msg_qs_bounded }

theorem npfp_enqueue_add_msg_to_q1 (qs : List (List message_data)) (a : Nat) (msg : message_data)
    (b : Nat) (h : b = a) : list_subequiv [b] qs (add_msg_to_q qs a msg) := by
  subst b
  intro i
  refine ⟨by simp [add_msg_to_q], ?_⟩
  intro hi
  have hne : a ≠ i := Ne.symm (by simpa using hi)
  simp [add_msg_to_q, hne]

/-- The lookup-after-insert step of the upstream enqueue annotation. -/
theorem add_msg_to_q_lookup (qs : List (List message_data)) (i : Nat)
    (msg : message_data) (q : List message_data) (hq : qs[i]? = some q) :
    q ++ [msg] = (add_msg_to_q qs i msg)[i]! := by
  obtain ⟨hi, hval⟩ := List.getElem?_eq_some_iff.mp hq
  simp [add_msg_to_q, hi, hval]

private theorem create_bitmap_subequiv {qs qs' : List (List message_data)} {indices : List Nat}
    (h : list_subequiv indices qs qs') : list_subequiv indices (create_bitmap qs) (create_bitmap qs') := by
  intro j
  obtain ⟨hlen, heq⟩ := h j
  exact ⟨by simpa [create_bitmap] using hlen, fun hj => by simp [create_bitmap, heq hj]⟩

theorem npfp_enqueue_create_bitmap_addmsg (prio : Nat) (qs : List (List message_data))
    (msg : message_data) (i : Nat) (h : prio = i) :
    list_subequiv [i] (create_bitmap qs) (create_bitmap (add_msg_to_q qs prio msg)) := by
  exact create_bitmap_subequiv (npfp_enqueue_add_msg_to_q1 qs prio msg i h.symm)

theorem npfp_enqueue_create_bitmap_addmsg2 (qs : List (List message_data)) (prio : Nat)
    (msg : message_data) (i : Nat) (h : i = prio) (hi : prio < qs.length) :
    (create_bitmap (add_msg_to_q qs prio msg))[i]? = some true := by
  subst i
  simp [create_bitmap, add_msg_to_q, hi]

/-- The upstream bounds the first set priority by the length of the queue bitmap. -/
theorem find_highest_prio_length (bm : List Bool) : find_highest_prio bm < (bm.length : Int) := by
  cases h : bm.findIdx? id with
  | none => simp [find_highest_prio, h]; omega
  | some i =>
    have hi := (List.findIdx?_eq_some_iff_getElem.mp h).1
    simpa [find_highest_prio, h] using hi

private theorem highest_bit_set (bm : List Bool) (h : 0 ≤ find_highest_prio bm) :
    bm[(find_highest_prio bm).toNat]? = some true := by
  cases hi : bm.findIdx? id with
  | none => simp [find_highest_prio, hi] at h
  | some i =>
    obtain ⟨hlt, hit, _⟩ := List.findIdx?_eq_some_iff_getElem.mp hi
    simpa [find_highest_prio, hi, List.getElem?_eq_getElem hlt] using congrArg some hit

theorem npfp_dequeue_nonempty (s : npfp_sched) (q : List message_data)
    (hp : 0 ≤ find_highest_prio (create_bitmap s.msg_qs))
    (hq : s.msg_qs[(find_highest_prio (create_bitmap s.msg_qs)).toNat]? = some q) : q ≠ [] := by
  intro he
  subst q
  have h := highest_bit_set _ hp
  simp only [create_bitmap, List.getElem?_map] at h
  rw [show s.msg_qs[(find_highest_prio (s.msg_qs.map (!·.isEmpty))).toNat]? = some [] from hq] at h
  contradiction

private theorem level_present (p : Int) (h : 0 ≤ p) : p.toNat? = some p.toNat := by
  obtain ⟨_, rfl⟩ := Int.eq_ofNat_of_zero_le h
  rfl

theorem get_highest_prio_msg_is_head (s : npfp_sched) (q : List message_data)
    (hp : 0 ≤ find_highest_prio (create_bitmap s.msg_qs))
    (hq : s.msg_qs[(find_highest_prio (create_bitmap s.msg_qs)).toNat]? = some q) :
    q.head? = get_highest_prio_msg s := by
  simp [get_highest_prio_msg, get_highest_prio_queue, get_highest_prio_level, level_present _ hp, hq]

theorem dequeue_queues (s : npfp_sched) (q : List message_data)
    (hp : 0 ≤ find_highest_prio (create_bitmap s.msg_qs))
    (hq : s.msg_qs[(find_highest_prio (create_bitmap s.msg_qs)).toNat]? = some q) :
    (npfp_dequeue_func s).msg_qs = s.msg_qs.set (find_highest_prio (create_bitmap s.msg_qs)).toNat q.tail := by
  simp [npfp_dequeue_func, get_highest_prio_level, Int.not_lt.mpr hp, level_present _ hp, hq]

theorem npfp_dequeue_callbacks (s : npfp_sched) :
    (npfp_dequeue_func s).callbacks = s.callbacks := by
  unfold npfp_dequeue_func
  split
  · rfl
  · split <;> rfl

theorem npfp_dequeue_empty (s : npfp_sched) (h : find_highest_prio (create_bitmap s.msg_qs) < 0) :
    npfp_dequeue_func s = s := by simp [npfp_dequeue_func, h]

theorem get_highest_prio_msg_none (s : npfp_sched) (h : find_highest_prio (create_bitmap s.msg_qs) < 0) :
    get_highest_prio_msg s = none := by
  have empty (p : Int) (hp : p < 0) : p.toNat? = none := by
    cases p with
    | ofNat n => exact (Int.not_lt.mpr (Int.natCast_nonneg n) hp).elim
    | negSucc _ => rfl
  simp [get_highest_prio_msg, get_highest_prio_queue, get_highest_prio_level, empty _ h]

theorem find_highest_prio_bounded (s : npfp_sched) :
    find_highest_prio (create_bitmap s.msg_qs) < num_priorities := by
  have h := find_highest_prio_length (create_bitmap s.msg_qs)
  rw [create_bitmap_length] at h
  exact h

theorem npfp_dequeue_qs_equiv (s : npfp_sched) :
    list_subequiv [(find_highest_prio (create_bitmap s.msg_qs)).toNat]
      s.msg_qs (npfp_dequeue_func s).msg_qs := by
  intro i
  by_cases h : find_highest_prio (create_bitmap s.msg_qs) < 0
  · simp [npfp_dequeue_empty s h]
  · have hp : 0 ≤ find_highest_prio (create_bitmap s.msg_qs) := by omega
    simp only [npfp_dequeue_func, h, ite_false, get_highest_prio_level, level_present _ hp,
        List.length_set, true_and]
    intro hi
    have hne : (find_highest_prio (create_bitmap s.msg_qs)).toNat ≠ i := Ne.symm (by simpa using hi)
    simp [hne]

theorem npfp_dequeue_head_tail (s : npfp_sched) (q : List message_data)
    (hp : 0 ≤ find_highest_prio (create_bitmap s.msg_qs))
    (hq : s.msg_qs[(find_highest_prio (create_bitmap s.msg_qs)).toNat]? = some q) :
    q.tail = (npfp_dequeue_func s).msg_qs[(find_highest_prio (create_bitmap s.msg_qs)).toNat]! := by
  rw [dequeue_queues _ _ hp hq]
  simp [(List.getElem?_eq_some_iff.mp hq).1]

theorem npfp_dequeue_bitmap (s : npfp_sched) (q : List message_data)
    (hp : 0 ≤ find_highest_prio (create_bitmap s.msg_qs))
    (hq : s.msg_qs[(find_highest_prio (create_bitmap s.msg_qs)).toNat]? = some q) :
    create_bitmap (npfp_dequeue_func s).msg_qs =
      (create_bitmap s.msg_qs).set (find_highest_prio (create_bitmap s.msg_qs)).toNat (!q.tail.isEmpty) := by
  rw [dequeue_queues _ _ hp hq]
  simp only [create_bitmap, List.map_set]

theorem npfp_dequeue_bitmap_unchanged (s : npfp_sched) (q : List message_data)
    (hp : 0 ≤ find_highest_prio (create_bitmap s.msg_qs))
    (hq : s.msg_qs[(find_highest_prio (create_bitmap s.msg_qs)).toNat]? = some q)
    (ht : q.tail ≠ []) : create_bitmap s.msg_qs = create_bitmap (npfp_dequeue_func s).msg_qs := by
  rw [npfp_dequeue_bitmap _ _ hp hq]
  have hit := highest_bit_set _ hp
  obtain ⟨hi, hv⟩ := List.getElem?_eq_some_iff.mp hit
  have ht' : (!q.tail.isEmpty) = true := by simp [ht]
  rw [ht', ← hv, List.set_getElem_self]

theorem npfp_dequeue_create_bitmap_equiv (s : npfp_sched) :
    list_subequiv [(find_highest_prio (create_bitmap s.msg_qs)).toNat]
      (create_bitmap s.msg_qs) (create_bitmap (npfp_dequeue_func s).msg_qs) :=
  create_bitmap_subequiv (npfp_dequeue_qs_equiv s)

theorem npfp_dequeue_create_bitmap_false (s : npfp_sched) (q : List message_data)
    (hp : 0 ≤ find_highest_prio (create_bitmap s.msg_qs))
    (hq : s.msg_qs[(find_highest_prio (create_bitmap s.msg_qs)).toNat]? = some q)
    (ht : q.tail = []) :
    (create_bitmap (npfp_dequeue_func s).msg_qs)[(find_highest_prio (create_bitmap s.msg_qs)).toNat]? = some false := by
  rw [npfp_dequeue_bitmap s q hp hq, ht, List.getElem?_set_self]
  · rfl
  · simpa [create_bitmap] using (List.getElem?_eq_some_iff.mp hq).1

-- Use the transition equations above during typing. Reducing this model while
-- checking a C step repeatedly expands queue lookup and the dependent record.
attribute [irreducible] npfp_dequeue_func

end RefinedCExamples.examples.scheduler.src.fdsched.scheduler_extra
