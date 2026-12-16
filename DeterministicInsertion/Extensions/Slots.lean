module

public import DeterministicInsertion.Extensions.ArrayBudget

/-!
# A parent's slot protocol

Use the creation history of the child copies. A slot in the preferred part has
been used exactly when its number occurred in that history. Overflow uses the
quotient and remainder of the number of earlier overflow allocations.
-/

@[expose] public section

open Finset
open scoped BigOperators

namespace DeterministicInsertion.Extension

variable {V : Type*}

def preferredUsed (pref : V → ℕ) (l : List V) : Finset ℕ := (l.map pref).toFinset

def overflowUsed (pref : V → ℕ) (l : List V) : ℕ := l.length - (preferredUsed pref l).card

def localCopies (pref : V → ℕ) (Q : ℕ) (l : List V) : ℕ :=
  if l.isEmpty then 0 else (overflowUsed pref l - 1) / Q + 1

def localSlot (pref : V → ℕ) (U Q : ℕ) (history : List V) (x : V) : ℕ × ℕ :=
  if pref x ∈ preferredUsed pref history then
    (overflowUsed pref history / Q, U + overflowUsed pref history % Q)
  else (0, pref x)

theorem mem_preferredUsed (pref : V → ℕ) {l : List V} {s : ℕ} :
    s ∈ preferredUsed pref l ↔ ∃ x ∈ l, pref x = s := by
  simp only [preferredUsed, List.mem_toFinset, List.mem_map]

theorem preferredUsed_append (pref : V → ℕ) (l r : List V) :
    preferredUsed pref (l ++ r) = preferredUsed pref l ∪ preferredUsed pref r := by
  simp [preferredUsed, List.toFinset_append]

theorem preferredUsed_card_le (pref : V → ℕ) (l : List V) :
    (preferredUsed pref l).card ≤ l.length := by
  unfold preferredUsed
  exact (List.toFinset_card_le _).trans_eq (List.length_map _)

theorem overflowUsed_append_one (pref : V → ℕ) (l : List V) (x : V) :
    overflowUsed pref (l ++ [x]) =
      overflowUsed pref l + (if pref x ∈ preferredUsed pref l then 1 else 0) := by
  have he : preferredUsed pref (l ++ [x]) = insert (pref x) (preferredUsed pref l) := by
    rw [preferredUsed_append]
    ext t
    simp [preferredUsed]
  unfold overflowUsed
  rw [he, List.length_append, List.length_singleton]
  by_cases h : pref x ∈ preferredUsed pref l
  · rw [ite_eq_left h, insert_eq_of_mem h]
    have := preferredUsed_card_le pref l
    omega
  · rw [ite_eq_right h, card_insert_of_notMem h]
    omega

theorem overflowUsed_mono_append (pref : V → ℕ) (l r : List V) :
    overflowUsed pref l ≤ overflowUsed pref (l ++ r) := by
  induction r using List.reverseRecOn with
  | nil => simp
  | append_singleton r x ih =>
    rw [← List.append_assoc, overflowUsed_append_one]
    exact ih.trans (Nat.le_add_right _ _)

theorem localCopies_positive (pref : V → ℕ) (Q : ℕ) {l : List V} (h : l ≠ []) :
    0 < localCopies pref Q l := by
  cases l with
  | nil => exact (h rfl).elim
  | cons x l => simp [localCopies]

theorem localCopies_mono_append (pref : V → ℕ) (Q : ℕ) (l r : List V) :
    localCopies pref Q l ≤ localCopies pref Q (l ++ r) := by
  cases l with
  | nil => simp [localCopies]
  | cons x l =>
    simp only [localCopies, List.isEmpty_cons, Bool.false_eq_true, ite_false, List.cons_append]
    exact Nat.succ_le_succ (Nat.div_le_div_right (Nat.sub_le_sub_right
      (overflowUsed_mono_append pref (x :: l) r) 1))

theorem extra_copies_le_overflow (pref : V → ℕ) (Q : ℕ) (l : List V) :
    Q * (localCopies pref Q l - 1) ≤ overflowUsed pref l := by
  unfold localCopies
  split
  · simp
  · rw [Nat.add_sub_cancel, Nat.mul_comm]
    exact (Nat.div_mul_le_self _ _).trans (Nat.sub_le ..)

theorem localSlot_in_bounds (pref : V → ℕ) {U Q : ℕ} (hQ : 0 < Q) {x : V} (hx : pref x < U) (l : List V) :
    (localSlot pref U Q l x).1 < localCopies pref Q (l ++ [x]) ∧ (localSlot pref U Q l x).2 < U + Q := by
  have hn : (l ++ [x]).isEmpty = false := by cases l <;> rfl
  by_cases h : pref x ∈ preferredUsed pref l
  · simp only [localSlot, ite_eq_left h, localCopies, hn, Bool.false_eq_true, ite_false,
      overflowUsed_append_one]
    rw [Nat.add_sub_cancel]
    exact ⟨Nat.lt_succ_self _, Nat.add_lt_add_left (Nat.mod_lt _ hQ) _⟩
  · rw [localSlot, ite_eq_right h]
    exact ⟨localCopies_positive _ _ (by cases l <;> simp), hx.trans_le (Nat.le_add_right _ _)⟩

theorem localSlot_distinct (pref : V → ℕ) {U Q : ℕ}
    {x y : V} (hx : pref x < U) (hy : pref y < U) (l r : List V) :
    localSlot pref U Q l x ≠ localSlot pref U Q (l ++ x :: r) y := by
  intro he
  by_cases hh : pref x ∈ preferredUsed pref l <;> by_cases hh' : pref y ∈ preferredUsed pref (l ++ x :: r)
  · rw [localSlot, ite_eq_left hh, localSlot, ite_eq_left hh'] at he
    have h₀ := congrArg Prod.fst he
    have h₁ := congrArg Prod.snd he
    simp only at h₀ h₁
    have he₀ := Nat.mod_add_div (overflowUsed pref l) Q
    have he₁ := Nat.mod_add_div (overflowUsed pref (l ++ x :: r)) Q
    rw [← h₀, ← Nat.add_left_cancel h₁] at he₁
    have h₂ : overflowUsed pref l < overflowUsed pref (l ++ x :: r) := by
      rw [show l ++ x :: r = (l ++ [x]) ++ r by simp [List.append_assoc]]
      exact (by rw [overflowUsed_append_one, ite_eq_left hh]; omega :
        overflowUsed pref l < overflowUsed pref (l ++ [x])).trans_le
        (overflowUsed_mono_append pref _ _)
    omega
  · rw [localSlot, ite_eq_left hh, localSlot, ite_eq_right hh'] at he
    have h := congrArg Prod.snd he
    simp only at h
    omega
  · rw [localSlot, ite_eq_right hh, localSlot, ite_eq_left hh'] at he
    have h := congrArg Prod.snd he
    simp only at h
    omega
  · rw [localSlot, ite_eq_right hh, localSlot, ite_eq_right hh'] at he
    have h := congrArg Prod.snd he
    simp only at h
    exact hh' ((mem_preferredUsed pref).mpr ⟨x, List.mem_append_right l List.mem_cons_self, h⟩)

def slotTrace (pref : V → ℕ) (U Q : ℕ) (past : List V) : List V → List (ℕ × ℕ)
  | [] => []
  | x :: r => localSlot pref U Q past x :: slotTrace pref U Q (past ++ [x]) r

theorem slotTrace_append (pref : V → ℕ) (U Q : ℕ) (l r past : List V) :
    slotTrace pref U Q past (l ++ r) =
      slotTrace pref U Q past l ++ slotTrace pref U Q (past ++ l) r := by
  induction l generalizing past with
  | nil => simp [slotTrace]
  | cons x l ih => simp only [List.cons_append, slotTrace, ih, List.append_assoc, List.nil_append]

theorem slotTrace_length (pref : V → ℕ) (U Q : ℕ) (l past : List V) :
    (slotTrace pref U Q past l).length = l.length := by
  induction l generalizing past with
  | nil => rfl
  | cons x r ih => simp only [slotTrace, List.length_cons, ih]

theorem slotTrace_nodup (pref : V → ℕ) {U Q : ℕ} (l past : List V)
    (hU : ∀ x ∈ l, pref x < U) : (slotTrace pref U Q past l).Nodup := by
  induction l generalizing past with
  | nil => exact List.nodup_nil
  | cons x r ih =>
    refine List.nodup_cons.mpr ⟨?_, ih _ (fun y hy => hU y (List.mem_cons_of_mem _ hy))⟩
    intro hm
    obtain ⟨i, hi⟩ := List.get_of_mem hm
    have he (r : List V) (past : List V) (i : ℕ) (h : i < (slotTrace pref U Q past r).length) :
        ∃ y ∈ r, ∃ l', (slotTrace pref U Q past r)[i] = localSlot pref U Q (past ++ l') y := by
      induction r generalizing past i with
      | nil => simp [slotTrace] at h
      | cons y r ir =>
        cases i with
        | zero => exact ⟨y, List.mem_cons_self, [], by simp [slotTrace]⟩
        | succ i =>
          obtain ⟨z, hz, l', he⟩ := ir (past ++ [y]) i (by simpa [slotTrace] using h)
          exact ⟨z, List.mem_cons_of_mem _ hz, y :: l', by simpa [slotTrace, List.append_assoc] using he⟩
    obtain ⟨y, hy, q, hy'⟩ := he r (past ++ [x]) i i.isLt
    rw [List.append_assoc, List.singleton_append] at hy'
    exact localSlot_distinct pref (hU x List.mem_cons_self) (hU y (List.mem_cons_of_mem _ hy)) past q (hi.symm.trans hy')

theorem overflow_due_to_copies [DecidableEq V] (pref : V → ℕ) (l : List V)
    (ordered : Prop) [Decidable ordered]
    (hinj : ordered → Set.InjOn pref {x | x ∈ l}) :
    overflowUsed pref l ≤ (if ordered then 0 else l.toFinset.card) + (l.length - l.toFinset.card) := by
  by_cases h : ordered
  · rw [ite_eq_left h, zero_add]
    have he : preferredUsed pref l = l.toFinset.image pref := by
      ext s
      simp [mem_preferredUsed, Finset.mem_image]
    unfold overflowUsed
    rw [he, card_image_of_injOn (show Set.InjOn pref (↑l.toFinset : Set V) from
      fun _ hx _ hy he => hinj h (List.mem_toFinset.mp hx) (List.mem_toFinset.mp hy) he)]
  · rw [ite_eq_right h]
    have hcard := List.toFinset_card_le l
    unfold overflowUsed
    omega

end DeterministicInsertion.Extension
