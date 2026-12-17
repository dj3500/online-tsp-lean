module

public import DeterministicInsertion.Extensions.ArrayOps

/-!
# Bounds for the operation counts of the array allocator

The counts of `ArrayOps` are bounded by sizes: the lengths of the lists that the code traverses,
the depth of a batch, and the exponents of the scales that it forms. This file proves the bounds
that do not depend on the invariants of the allocator: the generic counts (`findOps`, `dedupOps`,
`mergeSortOps`), the slots of a parent (`localSlotOps`), and a routing whose two functions are
called at a bounded price (`Routing.sortedCellsOps_le`).
-/

@[expose] public section

open Finset
open scoped BigOperators

namespace DeterministicInsertion.Extension

open Ops

/-- Rearranging a bound: equal counts. -/
theorem Ops.le_of_eq {a b : Ops} (h : a = b) : a ≤ b := h ▸ le_rfl

theorem findOps_le {β : Type*} (test : β → Bool) (cost : β → Ops) (l : List β) {b : Ops}
    (h : ∀ a ∈ l, cost a ≤ b) : findOps test cost l ≤ l.length • b := by
  induction l with
  | nil => exact Ops.zero_le _
  | cons a l ih =>
    rw [findOps, List.length_cons, Ops.succ_smul]
    refine Ops.add_le_add (h a List.mem_cons_self) ?_
    split
    · exact Ops.zero_le _
    · exact ih fun c hc => h c (List.mem_cons_of_mem _ hc)

theorem dedupOps_le {β : Type*} [DecidableEq β] (l : List β) :
    dedupOps l ≤ words (l.length * l.length) := by
  induction l with
  | nil => exact Ops.zero_le _
  | cons x l ih =>
    have hd : l.dedup.length ≤ l.length := (List.dedup_sublist l).length_le
    rw [dedupOps]
    refine (Ops.add_le_add ih (words_le_words (Nat.add_le_add_right hd 1))).trans ?_
    refine ⟨?_, le_rfl, le_rfl⟩
    simp only [Ops.add_word, Ops.words_word, List.length_cons]
    nlinarith

theorem mergeSortOps_le (m : ℕ) : mergeSortOps m ≤ words (7 * m * m) := by
  have key : ∀ m, (mergeSortOps m).word + 6 * m ≤ 7 * m * m ∧ (mergeSortOps m).mul = 0 ∧
      (mergeSortOps m).div = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      match m with
      | 0 => simp [mergeSortOps]
      | 1 => simp [mergeSortOps]
      | m + 2 =>
        have ha := ih ((m + 3) / 2) (by omega)
        have hb := ih ((m + 2) / 2) (by omega)
        simp only [mergeSortOps, Ops.add_word, Ops.add_mul, Ops.add_div, Ops.words_word,
          Ops.words_mul, Ops.words_div]
        refine ⟨?_, by omega, by omega⟩
        have hs : (m + 3) / 2 + (m + 2) / 2 = m + 2 := by omega
        have h₁ : 1 ≤ (m + 2) / 2 := by omega
        have h₂ : (m + 2) / 2 ≤ (m + 3) / 2 := by omega
        have h₃ : (m + 3) / 2 ≤ (m + 2) / 2 + 1 := by omega
        set a := (m + 3) / 2
        set b := (m + 2) / 2
        have hm : m + 2 = a + b := hs.symm
        rw [hm]
        nlinarith [ha.1, hb.1]
  obtain ⟨h₁, h₂, h₃⟩ := key m
  exact ⟨by simp only [Ops.words_word]; omega, by simp [h₂], by simp [h₃]⟩

theorem scaleOps_le (j : ℤ) : scaleOps j ≤ mults (2 * j.natAbs) + words 3 := by
  cases j with
  | ofNat n => exact ⟨by simp [scaleOps], by simp [scaleOps], by simp [scaleOps]⟩
  | negSucc n =>
    exact ⟨by simp [scaleOps], by simp [scaleOps, Int.natAbs_negSucc], by simp [scaleOps]⟩

section Slots

variable {V : Type*}

/-- A bound for `preferredUsedOps` on histories of at most `N` nodes, when a call of `pref` takes
at most `Q`. -/
def preferredUsedBound (N : ℕ) (Q : Ops) : Ops := N • (Q + words 1) + words (N * N)

/-- A bound for `overflowUsedOps`, as `preferredUsedBound`. -/
def overflowUsedBound (N : ℕ) (Q : Ops) : Ops := words (2 * N + 1) + preferredUsedBound N Q

/-- A bound for `localSlotOps`, as `preferredUsedBound`. -/
def localSlotBound (N : ℕ) (Q : Ops) : Ops :=
  2 • Q + preferredUsedBound N Q + words N + 2 • overflowUsedBound N Q + divs 2 + words 1

variable (pref : V → ℕ) (prefOps : V → Ops) {N : ℕ} {Q : Ops}

theorem preferredUsedOps_le (l : List V) (hQ : ∀ v, prefOps v ≤ Q) (hl : l.length ≤ N) :
    preferredUsedOps pref prefOps l ≤ preferredUsedBound N Q := by
  unfold preferredUsedOps preferredUsedBound
  refine Ops.add_le_add ((Ops.sum_le fun v _ => Ops.add_le_add (hQ v) le_rfl).trans
    (Ops.smul_le_smul hl le_rfl)) ((dedupOps_le _).trans (words_le_words ?_))
  rw [List.length_map]
  exact Nat.mul_le_mul hl hl

theorem overflowUsedOps_le (l : List V) (hQ : ∀ v, prefOps v ≤ Q) (hl : l.length ≤ N) :
    overflowUsedOps pref prefOps l ≤ overflowUsedBound N Q := by
  have hc : (preferredUsed pref l).card ≤ N := (preferredUsed_card_le pref l).trans hl
  have h := preferredUsedOps_le pref prefOps l hQ hl
  unfold overflowUsedOps overflowUsedBound
  calc
    _ ≤ words N + preferredUsedBound N Q + words (N + 1) := by gcongr
    _ = _ := by ops_eq

theorem localSlotOps_le (history : List V) (x : V) (hQ : ∀ v, prefOps v ≤ Q)
    (hl : history.length ≤ N) : localSlotOps pref prefOps history x ≤ localSlotBound N Q := by
  have hc : (preferredUsed pref history).card ≤ N := (preferredUsed_card_le pref history).trans hl
  have h₁ := preferredUsedOps_le pref prefOps history hQ hl
  have h₂ := overflowUsedOps_le pref prefOps history hQ hl
  unfold localSlotOps localSlotBound
  calc
    _ ≤ Q + preferredUsedBound N Q + words N +
        ((overflowUsedBound N Q + divs 1 + overflowUsedBound N Q + divs 1 + words 1) + Q) :=
      Ops.add_le_add (by gcongr; exact hQ x)
        ((Ops.ite_le_add _ _).trans (Ops.add_le_add (by gcongr) (hQ x)))
    _ = _ := by ops_eq

end Slots

namespace Routing

variable {V : Type*} [DecidableEq V] (C : Routing V) (P : RouteOps V)

/-- A bound for `ticketOps` on histories of at most `N` copies, when the calls of the functions
of the routing take at most `Pm` and `Qm`. -/
def ticketBound (N : ℕ) (Pm Qm : Ops) : Ops :=
  Pm + (N • (Pm + words 1) + words (2 * N)) + localSlotBound N Qm + words 2

/-- A bound for `ticketsOps` on at most `N` copies. -/
def ticketsBound (N : ℕ) (Pm Qm : Ops) : Ops := N • (ticketBound N Pm Qm + words (N + 2))

/-- A bound for the operations of one layer of `cellsOps` on at most `N` copies: the parents
(tickets, `map`, `firstCopies`), the second computation of the tickets, and the searches of the
parent copies. -/
def layerBound (N : ℕ) (Pm Qm : Ops) : Ops :=
  2 • ticketsBound N Pm Qm + words N + N • words (2 * N + 2) + N • (words (2 * N + 3) + mults 1)

/-- A bound for `cellsOps` with `h` layers on at most `N` copies. -/
def cellsBound (N h : ℕ) (Pm Qm : Ops) : Ops := h • layerBound N Pm Qm + words N

/-- A bound for `sortedCellsOps` with `h` layers on at most `N` copies. -/
def sortedCellsBound (N h : ℕ) (Pm Qm : Ops) : Ops :=
  cellsBound N h Pm Qm + words N + words (7 * N * N)

variable {N : ℕ} {Pm Qm : Ops}

theorem childHistory_length_le (i : ℕ) (p : V) (past : List (CopyId V)) :
    (C.childHistory i p past).length ≤ past.length := by
  unfold childHistory
  rw [List.length_map]
  exact List.length_filter_le _ _

theorem childHistoryOps_le (i : ℕ) (p : V) (past : List (CopyId V))
    (hP : ∀ v, P.parent i v ≤ Pm) (hl : past.length ≤ N) :
    C.childHistoryOps P i p past ≤ N • (Pm + words 1) + words (2 * N) := by
  unfold childHistoryOps
  exact Ops.add_le_add ((Ops.sum_le fun c _ => Ops.add_le_add (hP c.node) le_rfl).trans
    (Ops.smul_le_smul hl le_rfl))
    (words_le_words (Nat.mul_le_mul_left 2 ((C.childHistory_length_le i p past).trans hl)))

theorem ticketOps_le (i : ℕ) (past : List (CopyId V)) (x : CopyId V)
    (hP : ∀ v, P.parent i v ≤ Pm) (hQ : ∀ v, P.bin i v ≤ Qm) (hl : past.length ≤ N) :
    C.ticketOps P i past x ≤ ticketBound N Pm Qm := by
  unfold ticketOps ticketBound
  exact Ops.add_le_add (Ops.add_le_add (Ops.add_le_add (hP _)
    (C.childHistoryOps_le P i _ past hP hl))
    (localSlotOps_le _ _ _ _ hQ ((C.childHistory_length_le i _ past).trans hl))) le_rfl

theorem ticketsOps_le (i : ℕ) (past l : List (CopyId V))
    (hP : ∀ v, P.parent i v ≤ Pm) (hQ : ∀ v, P.bin i v ≤ Qm) (hl : past.length + l.length ≤ N) :
    C.ticketsOps P i past l ≤ l.length • (ticketBound N Pm Qm + words (N + 2)) := by
  induction l generalizing past with
  | nil => exact Ops.zero_le _
  | cons x r ih =>
    rw [ticketsOps, List.length_cons, Ops.succ_smul]
    simp only [List.length_cons] at hl
    have h₁ := C.ticketOps_le P i past x hP hQ (N := N) (by omega)
    have h₂ := ih (past ++ [x]) (by rw [List.length_append, List.length_singleton]; omega)
    exact Ops.add_le_add (Ops.add_le_add h₁
      (words_le_words (show past.length + 2 ≤ N + 2 by omega))) h₂

theorem firstCopiesOps_le (seen l : List (CopyId V)) (hl : seen.length + l.length ≤ N) :
    firstCopiesOps seen l ≤ l.length • words (2 * N + 2) := by
  induction l generalizing seen with
  | nil => exact Ops.zero_le _
  | cons x r ih =>
    rw [firstCopiesOps, List.length_cons, Ops.succ_smul]
    simp only [List.length_cons] at hl
    split
    · exact Ops.add_le_add (words_le_words (by omega)) (ih seen (by omega))
    · have h := ih (x :: seen) (by simp; omega)
      calc
        _ ≤ words (2 * seen.length) + (words 2 + r.length • words (2 * N + 2)) :=
          Ops.add_le_add le_rfl (Ops.add_le_add le_rfl h)
        _ ≤ words (2 * N + 2) + r.length • words (2 * N + 2) := by
          rw [← add_assoc]
          refine Ops.add_le_add ⟨?_, le_rfl, le_rfl⟩ le_rfl
          simp only [Ops.add_word, Ops.words_word]
          omega

theorem parentsOps_le (i : ℕ) (l : List (CopyId V))
    (hP : ∀ v, P.parent i v ≤ Pm) (hQ : ∀ v, P.bin i v ≤ Qm) (hl : l.length ≤ N) :
    C.parentsOps P i l ≤ ticketsBound N Pm Qm + words N + N • words (2 * N + 2) := by
  unfold parentsOps ticketsBound
  refine Ops.add_le_add (Ops.add_le_add ((C.ticketsOps_le P i [] l hP hQ (by simpa using hl)).trans
    (Ops.smul_le_smul hl le_rfl)) (words_le_words hl)) ?_
  refine (firstCopiesOps_le [] _ (by simpa using hl)).trans (Ops.smul_le_smul ?_ le_rfl)
  simpa using hl

theorem cellsOps_le (i depth : ℕ) (l : List (CopyId V))
    (hP : ∀ k v, P.parent k v ≤ Pm) (hQ : ∀ k, i ≤ k → k < i + depth → ∀ v, P.bin k v ≤ Qm)
    (hl : l.length ≤ N) : C.cellsOps P i depth l ≤ cellsBound N depth Pm Qm := by
  induction depth generalizing i l with
  | zero =>
    simp only [cellsOps, cellsBound]
    exact (words_le_words hl).trans (Ops.le_add_left _ _)
  | succ depth ih =>
    have hQi : ∀ v, P.bin i v ≤ Qm := hQ i le_rfl (by omega)
    have hps : (C.parents i l).length ≤ N := (C.parents_length_le i l).trans hl
    have h₁ := C.parentsOps_le P i l (hP i) hQi hl
    have h₂ := ih (i + 1) (C.parents i l) (fun k hk hk' => hQ k (by omega) (by omega)) hps
    have h₃ := (C.ticketsOps_le P i [] l (hP i) hQi (by simpa using hl)).trans
      (Ops.smul_le_smul hl le_rfl)
    have h₄ : ((C.tickets i [] l).map fun t =>
        findOps (fun p => p.1 = t.above) (fun _ => words 2)
            (C.cells (i + 1) depth (C.parents i l)) + words 1 +
          match ((C.cells (i + 1) depth (C.parents i l)).find? fun p => p.1 = t.above).bind
            Prod.snd with
          | none => 0
          | some _ => words 2 + mults 1).sum ≤ N • (words (2 * N + 3) + mults 1) := by
      refine (Ops.sum_le fun t _ => ?_).trans (Ops.smul_le_smul (by simpa using hl) le_rfl)
      have hf := findOps_le (fun p => p.1 = t.above) (fun _ => words 2)
        (C.cells (i + 1) depth (C.parents i l)) (b := words 2) (fun _ _ => le_rfl)
      rw [cells_length] at hf
      have hm : (match ((C.cells (i + 1) depth (C.parents i l)).find? fun p => p.1 = t.above).bind
            Prod.snd with
          | none => 0
          | some _ => words 2 + mults 1) ≤ words 2 + mults 1 := by
        split
        · exact Ops.zero_le _
        · exact le_rfl
      calc
        _ ≤ (C.parents i l).length • words 2 + words 1 + (words 2 + mults 1) := by gcongr
        _ ≤ N • words 2 + words 1 + (words 2 + mults 1) := by gcongr
        _ ≤ _ := by
          refine Ops.le_of_eq ?_
          ops_eq
    rw [cellsOps]
    calc
      _ ≤ (ticketsBound N Pm Qm + words N + N • words (2 * N + 2)) + cellsBound N depth Pm Qm +
          N • (ticketBound N Pm Qm + words (N + 2)) + N • (words (2 * N + 3) + mults 1) :=
        Ops.add_le_add (Ops.add_le_add (Ops.add_le_add h₁ h₂) h₃) h₄
      _ = _ := by
        unfold cellsBound layerBound ticketsBound
        ops_eq

theorem sortedCellsOps_le (h : ℕ) (l : List (CopyId V))
    (hP : ∀ k v, P.parent k v ≤ Pm) (hQ : ∀ k, k < h → ∀ v, P.bin k v ≤ Qm)
    (hl : l.length ≤ N) : C.sortedCellsOps P l h ≤ sortedCellsBound N h Pm Qm := by
  have hc : (C.cells 0 h l).length ≤ N := by rw [cells_length]; exact hl
  have hf : ((C.cells 0 h l).filterMap fun p => p.2.map (p.1, ·)).length ≤ N :=
    (List.length_filterMap_le _ _).trans hc
  unfold sortedCellsOps sortedCellsBound
  refine Ops.add_le_add (Ops.add_le_add (C.cellsOps_le P 0 h l hP
    (fun k _ hk => hQ k (by omega)) hl) (words_le_words hc)) ?_
  exact (mergeSortOps_le _).trans (words_le_words (Nat.mul_le_mul (Nat.mul_le_mul_left 7 hf) hf))

theorem sortedCells_key_mem (h : ℕ) (l : List (CopyId V)) {a : CopyId V × ℕ}
    (ha : a ∈ C.sortedCells l h) : a.1 ∈ l := by
  unfold sortedCells at ha
  obtain ⟨p, hp, he⟩ := List.mem_filterMap.mp ((sortOn_perm _ _).mem_iff.mp ha)
  obtain ⟨m, -, rfl⟩ := Option.map_eq_some_iff.mp he
  rw [← C.cells_keys 0 h l]
  exact List.mem_map_of_mem hp

theorem sortedCells_length_le (h : ℕ) (l : List (CopyId V)) :
    (C.sortedCells l h).length ≤ l.length := by
  unfold sortedCells
  rw [(sortOn_perm _ _).length_eq, ← C.cells_length 0 h l]
  exact List.length_filterMap_le _ _

theorem sortedCellsBound_mono {N h h' : ℕ} {Pm Qm : Ops} (hh : h ≤ h') :
    sortedCellsBound N h Pm Qm ≤ sortedCellsBound N h' Pm Qm := by
  unfold sortedCellsBound cellsBound
  gcongr

end Routing

section Binary

variable {α : Type*}

theorem recordAtOps_le (s : State α) (a : ℕ) : recordAtOps s a ≤ words (s.entries.length + 2) := by
  unfold recordAtOps
  refine (Ops.add_le_add (findOps_le _ _ _ (b := words 1) fun _ _ => le_rfl) le_rfl).trans ?_
  ops_le

theorem recordClimbOps_le (s : State α) (lo : ℤ) (k a : ℕ) :
    recordClimbOps s lo k a ≤ k • words (s.entries.length + 6) := by
  induction k with
  | zero => exact Ops.zero_le _
  | succ k ih =>
    rw [recordClimbOps]
    calc
      _ ≤ k • words (s.entries.length + 6) + words (s.entries.length + 2) + words 3 :=
        Ops.add_le_add (Ops.add_le_add ih (recordAtOps_le _ _)) le_rfl
      _ ≤ _ := by
        refine ⟨?_, ?_, ?_⟩ <;> simp only [Ops.add_word, Ops.add_mul, Ops.add_div, Ops.smul_word,
          Ops.smul_mul, Ops.smul_div, Ops.words_word, Ops.words_mul, Ops.words_div] <;> nlinarith

theorem recordAncestorOps_le (s : State α) (lo j : ℤ) (a : ℕ) :
    recordAncestorOps s lo j a ≤ words 2 + (j - lo).toNat • words (s.entries.length + 6) :=
  Ops.add_le_add le_rfl (recordClimbOps_le _ _ _ _)

theorem slotFractionOps_le (g : ℕ) (j : ℤ) :
    slotFractionOps g j ≤ mults (2 * j.natAbs + 2 * (j - g).natAbs + 6) + words 10 := by
  unfold slotFractionOps
  calc
    _ ≤ (mults (2 * j.natAbs) + words 3) + words 1 + (mults (2 * (j - g).natAbs) + words 3) +
        words 1 + mults 6 + words 2 := by
      gcongr
      · exact scaleOps_le j
      · exact scaleOps_le _
    _ = _ := by ops_eq

theorem beforeOps_le (x p : Entry α) {N : ℕ} (hx : x.key.length ≤ N) (hp : p.key.length ≤ N) :
    beforeOps x p ≤ words (14 * N) := by
  have h := lexCells_le x.key p.key
  unfold beforeOps
  exact words_le_words (by omega)

theorem rationalSlotOps_le (g : ℕ) (j : ℤ) (p x : Entry α) {N : ℕ} (hx : x.key.length ≤ N)
    (hp : p.key.length ≤ N) :
    rationalSlotOps g j p x ≤
      words (14 * N + 13) + mults (2 * j.natAbs + 2 * (j - g).natAbs + 6) + divs 1 := by
  unfold rationalSlotOps
  calc
    _ ≤ words (14 * N) + (mults (2 * j.natAbs + 2 * (j - g).natAbs + 6) + words 10) + divs 1 +
        words 3 :=
      Ops.add_le_add (Ops.add_le_add (Ops.add_le_add (beforeOps_le x p hx hp)
        (slotFractionOps_le g j)) le_rfl) le_rfl
    _ = _ := by ops_eq

/-- The key of the record of an age in a state of the guide has at most as many tokens as the
state has entries. -/
theorem _root_.DeterministicInsertion.Runs.recordAt_key_length [MetricSpace α] {xs : List α}
    {s : State α} (h : Runs xs s) (a : ℕ) : (recordAt s a).key.length ≤ s.entries.length := by
  unfold recordAt
  cases hf : s.entries.find? (fun p => p.age = a) with
  | none =>
    have hpos : 0 < s.entries.length := List.length_pos_of_mem s.root_mem
    simp [Entry.key, Entry.root]
    omega
  | some p => exact h.key_length_le (List.mem_of_find?_eq_some hf)

/-- The operations of a call of `parent` of `binaryRouting`, on a state with at most `N`
entries. -/
def routeParentBound (g N : ℕ) : Ops := words (5 + g * (N + 6)) + mults 2

/-- The operations of a call of `bin` of `binaryRouting`, on a state with at most `N` entries
whose keys have at most `N` tokens, at a level `j` with `|j|, |j - g| ≤ E`. -/
def routeBinBound (g N E : ℕ) : Ops :=
  words (16 * N + g * (N + 6) + 26) + mults (4 * E + 2 * g + 9) + divs 2

theorem binaryRouteOps_parent_le (s : State α) (base : ℤ) (g i v : ℕ) :
    (binaryRouteOps s base g).parent i v ≤ routeParentBound g s.entries.length := by
  have he : (bandLevel base g (i + 1) - bandLevel base g i).toNat = g := by
    simp only [bandLevel]; push_cast; ring_nf; simp
  change words 3 + mults 2 +
    recordAncestorOps s (bandLevel base g i) (bandLevel base g (i + 1)) v ≤ _
  refine (Ops.add_le_add le_rfl (recordAncestorOps_le _ _ _ _)).trans (Ops.le_of_eq ?_)
  rw [he]
  unfold routeParentBound
  ops_eq

theorem binaryRouteOps_bin_le (s : State α) (base : ℤ) (g i u : ℕ) {N E : ℕ}
    (hN : s.entries.length ≤ N) (hkey : ∀ a, (recordAt s a).key.length ≤ N)
    (hj : (bandLevel base g (i + 1)).natAbs ≤ E) (hj' : (bandLevel base g (i + 1) - g).natAbs ≤ E) :
    (binaryRouteOps s base g).bin i u ≤ routeBinBound g N E := by
  have he : (bandLevel base g (i + 1) - bandLevel base g i).toNat = g := by
    simp only [bandLevel]; push_cast; ring_nf; simp
  let j := bandLevel base g (i + 1)
  let p := recordAncestor s (bandLevel base g i) j u
  change words 3 + mults 2 + recordAncestorOps s (bandLevel base g i) j u + preferredOps g +
      words 1 + recordAtOps s p + recordAtOps s u +
      rationalSlotOps g j (recordAt s p) (recordAt s u) + words 1 ≤ _
  have h₁ := recordAncestorOps_le s (bandLevel base g i) j u
  rw [he] at h₁
  have h₂ := rationalSlotOps_le g j (recordAt s p) (recordAt s u) (hkey u) (hkey p)
  calc
    _ ≤ words 3 + mults 2 + (words 2 + g • words (s.entries.length + 6)) +
        (mults (2 * g + 1) + words 2 + divs 1) + words 1 + words (s.entries.length + 2) +
        words (s.entries.length + 2) +
        (words (14 * N + 13) + mults (2 * j.natAbs + 2 * (j - g).natAbs + 6) + divs 1) +
        words 1 :=
      Ops.add_le_add (Ops.add_le_add (Ops.add_le_add (Ops.add_le_add (Ops.add_le_add
        (Ops.add_le_add (Ops.add_le_add le_rfl h₁) le_rfl) le_rfl) (recordAtOps_le _ _))
        (recordAtOps_le _ _)) h₂) le_rfl
    _ ≤ words 3 + mults 2 + (words 2 + g • words (N + 6)) +
        (mults (2 * g + 1) + words 2 + divs 1) + words 1 + words (N + 2) + words (N + 2) +
        (words (14 * N + 13) + mults (2 * E + 2 * E + 6) + divs 1) + words 1 := by
      gcongr
    _ ≤ _ := by
      unfold routeBinBound
      refine ⟨?_, ?_, ?_⟩ <;> simp <;> ring_nf <;> omega

theorem binarySiteOps_le (d : α → α → BinaryDistance) (s : State α) (x : α) :
    binarySiteOps d s x ≤ words (s.entries.length + 2) := by
  unfold binarySiteOps
  refine (Ops.add_le_add (findOps_le _ _ _ (b := words 1) fun _ _ => le_rfl) le_rfl).trans ?_
  ops_le

/-- A bound for `copiesOps` on a state with at most `N` entries and at most `N` requests, when
every climb takes at most `Lc` steps. -/
def copiesBound (N Lc : ℕ) : Ops := words (2 * N) + N • (words (N + 8) + Lc • words (N + 6))

theorem copiesOps_le (d : α → α → BinaryDistance) (s : State α) (base : ℤ) (batch : List α)
    {N Lc : ℕ} (hN : s.entries.length ≤ N) (hb : batch.length ≤ N)
    (hclimb : ∀ x ∈ batch,
      (base - min ((binarySite d s x).birth.untopD 0) base).toNat ≤ Lc) :
    copiesOps d s base batch ≤ copiesBound N Lc := by
  unfold copiesOps copiesBound
  refine Ops.add_le_add (words_le_words (by omega)) ((Ops.sum_le fun x hx => ?_).trans
    (Ops.smul_le_smul hb le_rfl))
  have h₁ := binarySiteOps_le d s x
  have h₂ := recordAncestorOps_le s (min ((binarySite d s x).birth.untopD 0) base) base
    (binarySite d s x).age
  dsimp only
  calc
    _ ≤ words (s.entries.length + 2) + words 1 +
        (words 2 + (base - min ((binarySite d s x).birth.untopD 0) base).toNat •
          words (s.entries.length + 6)) + words 2 := by gcongr
    _ ≤ words (N + 2) + words 2 + (words 2 + Lc • words (N + 6)) + words 2 := by
      gcongr
      · norm_num
      · exact hclimb x hx
    _ = _ := by ops_eq

/-- A bound for `depthOps g N` when `binaryDepth g N ≤ D`. -/
def depthBound (g D : ℕ) : Ops := words (3 * D + 3) + mults ((D + 1) * (2 * (g * D) + 3))

theorem depthTestOps_le (g h D : ℕ) (hh : h ≤ D) :
    depthTestOps g h ≤ words 2 + mults (2 * (g * D) + 3) := by
  unfold depthTestOps
  split
  · have : g * h ≤ g * D := Nat.mul_le_mul_left g hh
    exact ⟨by simp, by simp; omega, by simp⟩
  · exact ⟨by simp, by simp, by simp⟩

theorem depthOps_le (g N D : ℕ) (hD : binaryDepth g N ≤ D) : depthOps g N ≤ depthBound g D := by
  unfold depthOps depthBound
  split
  · have hs : ((List.range (binaryDepth g N + 1)).map (depthTestOps g)).sum ≤
        (D + 1) • (words 2 + mults (2 * (g * D) + 3)) :=
      (Ops.sum_le fun h hh => depthTestOps_le g h D (by
        have := List.mem_range.mp hh; omega)).trans
        (Ops.smul_le_smul (by rw [List.length_range]; omega) le_rfl)
    calc
      _ ≤ words 1 + ((D + 1) • (words 2 + mults (2 * (g * D) + 3)) + words D) := by gcongr
      _ = _ := by ops_eq
  · exact ⟨by simp, by simp, by simp⟩

/-- A bound for `reservationOps g s b` when `b.number ≤ q` and the depth of `b` is at most `D`. -/
def reservationBound (g q D : ℕ) : Ops :=
  rootCopiesOps g + radixOps g + mults q + depthBound g D + mults (D + 1)

theorem reservationOps_le (g s : ℕ) (b : Batch) {q D : ℕ} (hq : b.number ≤ q)
    (hD : binaryDepth g (b.capacity s) ≤ D) : reservationOps g s b ≤ reservationBound g q D := by
  unfold reservationOps reservationBound
  calc
    _ ≤ rootCopiesOps g + radixOps g + mults q + depthBound g D + mults D + mults 1 := by
      gcongr
      exact depthOps_le g _ D hD
    _ = _ := by ops_eq

theorem layoutWithOps_le (sizeOps : Batch → Ops) (a : StreamState α) {N : ℕ} {R : Ops}
    (hb : a.batches.length ≤ N) (hs : ∀ b ∈ a.batches, sizeOps b ≤ R)
    (hl : a.active.length + a.sealed.length ≤ N) :
    a.layoutWithOps sizeOps ≤ N • R + words (4 * N + 1) := by
  have ht : a.batches.tail.length ≤ N := by rw [List.length_tail]; omega
  unfold StreamState.layoutWithOps
  calc
    _ ≤ N • R + words (2 * N + 1) + words (2 * N) := by
      refine Ops.add_le_add (Ops.add_le_add ((Ops.sum_le fun b hb' => hs b
        (List.mem_of_mem_tail hb')).trans (Ops.smul_le_smul ht le_rfl)) (words_le_words ?_))
        (words_le_words ?_) <;> omega
    _ = _ := by ops_eq

theorem cycleOps_le (l : List α) :
    cycleOps l ≤ words (3 * l.length + 1) + mults (3 * l.length) := by
  cases l with
  | nil => exact ⟨by simp [cycleOps], by simp [cycleOps], by simp [cycleOps]⟩
  | cons a l =>
    refine Ops.le_of_eq ?_
    simp only [cycleOps, pathOps, List.length_append, List.length_cons]
    ops_eq

/-- A bound for `bandOps D` when `D.width ≤ W`. -/
def bandBound (W : ℕ) : Ops :=
  words (5 + candidateOps W) + (4 * W + 1) • (mults (4 * W + 2) + words 4) + mults (4 * W + 2) +
    words 5

theorem bandOps_le (D : BinaryDistance) {W : ℕ} (hW : D.width ≤ W) : bandOps D ≤ bandBound W := by
  have hscale (j : ℤ) (hj : j ∈ roundCandidates D.width) :
      scaleOps j + mults 2 + words 1 ≤ mults (4 * W + 2) + words 4 := by
    have h := candidate_exponent_bound hj
    calc
      _ ≤ mults (2 * j.natAbs) + words 3 + mults 2 + words 1 := by
        gcongr
        exact scaleOps_le j
      _ ≤ mults (2 * (2 * W)) + words 3 + mults 2 + words 1 := by gcongr; omega
      _ = _ := by ops_eq
  have hfind : findOps (fun j => D.le (binaryScale j)) (fun j => scaleOps j + mults 2 + words 1)
      (roundCandidates D.width) ≤ (4 * W + 1) • (mults (4 * W + 2) + words 4) :=
    (findOps_le _ _ _ hscale).trans
      (Ops.smul_le_smul (by rw [roundCandidates_length]; omega) le_rfl)
  have hlast : (match roundBinary D D.width with
      | none => 0
      | some k => scaleOps k + mults 2 + words 1 + if (binaryScale k).le D then 0 else words 1) ≤
      mults (4 * W + 2) + words 5 := by
    split
    · exact Ops.zero_le _
    · rename_i k hk
      have hm : k ∈ roundCandidates D.width := List.mem_of_find?_eq_some hk
      calc
        _ ≤ mults (4 * W + 2) + words 4 + words 1 :=
          Ops.add_le_add (hscale k hm) (Ops.ite_le (Ops.zero_le _) le_rfl)
        _ = _ := by ops_eq
  have hc : candidateOps D.width ≤ candidateOps W := by unfold candidateOps; omega
  unfold bandOps bandBound
  split
  · exact ⟨by simp, by simp, by simp⟩
  · split
    · exact ⟨by simp, by simp, by simp⟩
    · calc
        _ ≤ words 1 + (words 1 + (words (3 + candidateOps W) +
            (4 * W + 1) • (mults (4 * W + 2) + words 4) + (mults (4 * W + 2) + words 5))) :=
          Ops.add_le_add le_rfl (Ops.add_le_add le_rfl (Ops.add_le_add (Ops.add_le_add
            (words_le_words (by omega)) hfind) hlast))
        _ = _ := by ops_eq

theorem nthRootGoOps_le (k a fuel guess : ℕ) :
    nthRootGoOps k a fuel guess ≤ fuel • (words 5 + mults (k + 2) + divs 2) := by
  induction fuel generalizing guess with
  | zero => exact Ops.zero_le _
  | succ fuel ih =>
    rw [nthRootGoOps, Ops.succ_smul]
    refine Ops.add_le_add le_rfl ?_
    split
    · exact ih _
    · exact Ops.zero_le _

theorem nthRootOps_le (q a : ℕ) : nthRootOps q a ≤ a • (words 5 + mults q + divs 2) := by
  match q with
  | 0 => exact Ops.zero_le _
  | 1 => exact Ops.zero_le _
  | k + 2 => exact nthRootGoOps_le k a a a

/-- A bound for `growthOps n q`. -/
def growthBound (n q : ℕ) : Ops := words 3 + n • (words 5 + mults q + divs 2)

theorem growthOps_le (n q : ℕ) : growthOps n q ≤ growthBound n q := by
  unfold growthOps growthBound
  split
  · exact ⟨by simp; omega, by simp, by simp⟩
  · calc
      _ ≤ words 1 + (words 2 + n • (words 5 + mults q + divs 2)) := by
        gcongr
        exact (nthRootOps_le q (n - 1)).trans (Ops.smul_le_smul (by omega) le_rfl)
      _ = _ := by ops_eq

/-- A bound for the work of `binaryArray` done once (`setupOps`). -/
def setupBound (q n : ℕ) : Ops := cutoffOps q + words 1 + growthBound n q + mults 2

theorem setupOps_le (q n : ℕ) : setupOps q n ≤ setupBound q n := by
  unfold setupOps setupBound
  rw [add_assoc (cutoffOps q + words 1)]
  refine Ops.add_le_add le_rfl ?_
  split
  · exact Ops.zero_le _
  · exact Ops.add_le_add (growthOps_le n q) le_rfl

theorem routeParentBound_mono (g : ℕ) {N N' : ℕ} (h : N ≤ N') :
    routeParentBound g N ≤ routeParentBound g N' := by
  unfold routeParentBound
  gcongr

theorem binaryCopies_length (d : α → α → BinaryDistance) (s : State α) (base : ℤ)
    (batch : List α) : (binaryCopies d s base batch).length = batch.length := by
  simp [binaryCopies]

theorem binaryCopies_serial_lt (d : α → α → BinaryDistance) (s : State α) (base : ℤ)
    (batch : List α) {c : CopyId ℕ} (hc : c ∈ binaryCopies d s base batch) :
    c.serial < batch.length := by
  unfold binaryCopies at hc
  obtain ⟨⟨x, i⟩, hm, rfl⟩ := List.mem_map.mp hc
  exact (List.mem_zipIdx' hm).1

/-- A bound for `occupiedOps` on a state with at most `N` entries (whose records have keys of at
most `N` tokens) and at most `N` requests, for a depth at most `H`, when every climb of a copy and
every exponent `|j|` and `|j - g|` of a slot are at most `L`. -/
def occupiedBound (g N H L : ℕ) : Ops :=
  depthBound g H + mults 1 + words 2 + preferredOps g + overflowOps g + copiesBound N L +
    Routing.sortedCellsBound N H (routeParentBound g N) (routeBinBound g N L) + N • words (N + 2)

theorem occupiedOps_le (d : α → α → BinaryDistance) (s : State α) (g N' : ℕ) (j : ℤ)
    (batch : List α) {N H L : ℕ}
    (hN : s.entries.length ≤ N) (hkey : ∀ a, (recordAt s a).key.length ≤ N)
    (hb : batch.length ≤ N) (hH : binaryDepth g N' ≤ H)
    (hclimb : ∀ x ∈ batch, (j - g * binaryDepth g N' -
      min ((binarySite d s x).birth.untopD 0) (j - g * binaryDepth g N')).toNat ≤ L)
    (hE : ∀ i < binaryDepth g N', (bandLevel (j - g * binaryDepth g N') g (i + 1)).natAbs ≤ L ∧
      (bandLevel (j - g * binaryDepth g N') g (i + 1) - g).natAbs ≤ L) :
    occupiedOps d s g N' j batch ≤ occupiedBound g N H L := by
  let h := binaryDepth g N'
  let base := j - (g : ℤ) * h
  let C := binaryRouting d s base g
  let l := binaryCopies d s base batch
  have hl : l.length ≤ N := by rw [binaryCopies_length]; exact hb
  have hsort := C.sortedCellsOps_le (binaryRouteOps s base g) h l
    (Pm := routeParentBound g N) (Qm := routeBinBound g N L)
    (fun k v => (binaryRouteOps_parent_le s base g k v).trans (routeParentBound_mono g hN))
    (fun k hk v => binaryRouteOps_bin_le s base g k v hN hkey (hE k hk).1 (hE k hk).2) hl
  have hlast :
      ((C.sortedCells l h).map fun a => words (a.1.serial + 2)).sum ≤ N • words (N + 2) := by
    refine (Ops.sum_le fun a ha => words_le_words ?_).trans
      (Ops.smul_le_smul ((C.sortedCells_length_le h l).trans hl) le_rfl)
    have := binaryCopies_serial_lt d s base batch (C.sortedCells_key_mem h l ha)
    omega
  unfold occupiedOps occupiedBound
  calc
    _ ≤ depthBound g H + mults 1 + words 1 + preferredOps g + overflowOps g + words 1 +
        copiesBound N L +
        Routing.sortedCellsBound N H (routeParentBound g N) (routeBinBound g N L) +
        N • words (N + 2) :=
      Ops.add_le_add (Ops.add_le_add (Ops.add_le_add (Ops.add_le_add (Ops.add_le_add
        (Ops.add_le_add (Ops.add_le_add (Ops.add_le_add (depthOps_le g N' H hH) le_rfl) le_rfl)
          le_rfl) le_rfl) le_rfl) (copiesOps_le d s base batch hN hb hclimb))
        (hsort.trans (Routing.sortedCellsBound_mono hH))) hlast
    _ = _ := by ops_eq

theorem readOps_le (d : α → α → BinaryDistance) (t : State α) (g s : ℕ) (xs : List α) (b : Batch)
    {N q H L : ℕ} (hq : b.number ≤ q) (hxs : xs.length ≤ N)
    (hocc : occupiedOps d t g (b.capacity s) b.level (suffix xs b.used) ≤ occupiedBound g N H L) :
    readOps d t g s xs b ≤ mults q + words (2 * N + 1) + occupiedBound g N H L := by
  unfold readOps suffixOps
  exact Ops.add_le_add (Ops.add_le_add (mults_le_mults hq) (words_le_words (by omega))) hocc

theorem stepWithOps_le (sizeOps readOps : Batch → Ops) (s : ℕ) (a : StreamState α)
    (j : Option ℤ) {N q : ℕ} {Rd Ly : Ops} (hsealed : a.sealed.length ≤ N)
    (hnum : ∀ b ∈ a.batches, b.number ≤ q)
    (hread : ∀ j' b, j = some j' → (scheduleStep s j' a.batches).head? = some b → readOps b ≤ Rd)
    (hlay : a.layoutWithOps sizeOps ≤ Ly) :
    a.stepWithOps sizeOps readOps s j ≤ words (N + 8) + mults q + Rd + Ly := by
  have hbase : words 4 + Rd + Ly ≤ words (N + 8) + mults q + Rd + Ly := by
    ops_le
  cases j with
  | none =>
    simp only [StreamState.stepWithOps]
    ops_le
  | some j =>
    simp only [StreamState.stepWithOps]
    cases hb : a.batches with
    | nil =>
      have hr := hread j (newBatch j) rfl (by simp [scheduleStep, hb])
      dsimp only
      calc
        _ ≤ words 2 + Rd + Ly + words 2 := by gcongr
        _ ≤ _ := by
          refine le_trans (Ops.le_of_eq ?_) hbase
          ops_eq
    | cons b rest =>
      have hbq : b.number ≤ q := hnum b (by rw [hb]; exact List.mem_cons_self)
      dsimp only
      by_cases hl : b.level = j
      · by_cases hu : b.used < b.capacity s
        · have hr := hread j {b with used := b.used + 1} rfl (by simp [scheduleStep, hb, hl, hu])
          rw [ite_eq_left hl, ite_eq_left hu]
          calc
            _ ≤ words 1 + (mults q + words 1 + (words 2 + Rd + words 2)) := by gcongr
            _ ≤ _ := by ops_le
        · have hr := hread j ⟨j, b.number + 1, 1⟩ rfl (by simp [scheduleStep, hb, hl, hu])
          rw [ite_eq_left hl, ite_eq_right hu]
          calc
            _ ≤ words 1 + (mults q + words 1 + (words 2 + Rd + Ly + words 2)) := by gcongr
            _ ≤ _ := by ops_le
      · have hr := hread j (newBatch j) rfl (by simp [scheduleStep, hb, hl])
        rw [ite_eq_right hl]
        calc
          _ ≤ words 1 + (words 2 + Rd + Ly + words 2) := by gcongr
          _ ≤ _ := by ops_le

end Binary

end DeterministicInsertion.Extension
