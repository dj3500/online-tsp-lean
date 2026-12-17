module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.List.Chain
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Cyclic distances and random Hamiltonian cycles

This file contains the counting part of the lower bound for randomized algorithms
(`DeterministicInsertion.LowerBound.randomized_lower_bound`). A permutation `ρ` of `Fin m`
describes a Hamiltonian cycle `H_ρ` on the vertices `Fin m`: the vertex `a` is at the *position*
`ρ a`, and `H_ρ` visits the vertices at the positions `0, 1, …, m - 1` in this order and then
returns to the first one. A uniformly random `ρ` gives a uniformly random Hamiltonian cycle.

* `cycDist n x y` is the distance between the positions `x` and `y` on a cycle of length `n`, the
  number of edges of the shorter of the two arcs between them. In particular, the path of `H_ρ`
  between the vertices `a` and `b` has `cycDist m (ρ a) (ρ b)` edges.
* `card_close_le`: for distinct vertices `a` and `b` and every `s`, at most `2 s m! / (m - 1)`
  of the `m!` permutations `ρ` have `cycDist m (ρ a) (ρ b) ≤ s`. In other words, `a` and `b` are
  joined by a path of at most `s` edges of a uniformly random Hamiltonian cycle with probability at
  most `2 s / (m - 1)`.
* `cyclicClosePairs s ρ π` is the number of cyclically consecutive pairs `(a, b)` of a sequence `π`
  of vertices with `cycDist m (ρ a) (ρ b) ≤ s`. By `sum_cyclicClosePairs_le`, its sum over all `ρ`
  is at most `k · 2 s m! / (m - 1)` for a sequence of `k ≥ 2` distinct vertices.
-/

@[expose] public section

open Equiv Finset

namespace DeterministicInsertion.LowerBound

/-! ### Cyclic distance -/

/-- The distance between `x` and `y` on a cycle of length `n` whose points are numbered
`0, 1, …, n - 1` in cyclic order: the number of edges on the shorter of the two arcs of the cycle
between them. Here `x - y + (y - x) = |x - y|`, in truncated subtraction. -/
def cycDist (n x y : ℕ) : ℕ := min (x - y + (y - x)) (n - (x - y + (y - x)))

theorem cycDist_comm (n x y : ℕ) : cycDist n x y = cycDist n y x := by
  unfold cycDist; omega

@[simp] theorem cycDist_self (n x : ℕ) : cycDist n x x = 0 := by
  unfold cycDist; omega

/-- The triangle inequality for the cyclic distance. -/
theorem cycDist_triangle {n x y z : ℕ} (hx : x < n) (hy : y < n) (hz : z < n) :
    cycDist n x z ≤ cycDist n x y + cycDist n y z := by
  unfold cycDist; omega

theorem cycDist_pos {n x y : ℕ} (hx : x < n) (hy : y < n) (h : x ≠ y) : 0 < cycDist n x y := by
  unfold cycDist; omega

/-- Subdividing every edge of a cycle doubles the cyclic distances. -/
theorem cycDist_two_mul (n x y : ℕ) : cycDist (2 * n) (2 * x) (2 * y) = 2 * cycDist n x y := by
  unfold cycDist; omega

/-! ### Counting permutations -/

variable {m : ℕ}

/-- At most `2 s` positions other than `p` are within cyclic distance `s` of `p`, namely the
positions `p ± 1, …, p ± s` modulo `m`. -/
theorem card_near_le (p : Fin m) (s : ℕ) :
    (univ.filter fun q : Fin m => q ≠ p ∧ cycDist m p q ≤ s).card ≤ 2 * s := by
  -- The number of steps forward from `p` to `q` along the cycle.
  let f : Fin m → ℕ := fun q => if (p : ℕ) ≤ q then q - p else q + m - p
  calc (univ.filter fun q : Fin m => q ≠ p ∧ cycDist m p q ≤ s).card
      ≤ (Icc 1 s ∪ (Icc 1 s).image (m - ·)).card := by
        apply card_le_card_of_injOn f
        · intro q hq
          simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hq
          have hq' : (q : ℕ) ≠ p := fun h => hq.1 (Fin.ext h)
          have hq₁ := q.isLt
          have hp₁ := p.isLt
          have hs := hq.2
          unfold cycDist at hs
          simp only [coe_union, coe_Icc, coe_image, Set.mem_union, Set.mem_Icc, Set.mem_image]
          by_cases h : f q ≤ s
          · left
            simp only [f] at h ⊢
            split_ifs at h ⊢ <;> omega
          · right
            refine ⟨m - f q, ?_, ?_⟩ <;> simp only [f] at h ⊢ <;> split_ifs at h ⊢ <;> omega
        · intro q _ q' _ h
          have := q.isLt
          have := q'.isLt
          simp only [f] at h
          exact Fin.ext (by split_ifs at h <;> omega)
    _ ≤ (Icc 1 s).card + ((Icc 1 s).image (m - ·)).card := card_union_le _ _
    _ ≤ s + s := add_le_add (by simp) (card_image_le.trans (by simp))
    _ = 2 * s := by omega

/-- Relabeling by the transposition of `b` and `b'`: for vertices `b, b'` other than `a`, the
same number of permutations `ρ` put `ρ b` and `ρ b'` within cyclic distance `s` of `ρ a`. -/
theorem card_close_eq {a b b' : Fin m} (hb : b ≠ a) (hb' : b' ≠ a) (s : ℕ) :
    (univ.filter fun ρ : Perm (Fin m) => cycDist m (ρ a) (ρ b) ≤ s).card =
      (univ.filter fun ρ : Perm (Fin m) => cycDist m (ρ a) (ρ b') ≤ s).card := by
  have ha : swap b b' a = a := swap_apply_of_ne_of_ne hb.symm hb'.symm
  apply card_nbij' (fun ρ => ρ * swap b b') (fun ρ => ρ * swap b b')
  · intro ρ hρ
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hρ ⊢
    simpa [Perm.mul_apply, ha, swap_apply_right] using hρ
  · intro ρ hρ
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hρ ⊢
    simpa [Perm.mul_apply, ha, swap_apply_left] using hρ
  · intro ρ _
    simp [mul_assoc]
  · intro ρ _
    simp [mul_assoc]

/-- **Counting.** For distinct vertices `a` and `b`, at most `2 s m! / (m - 1)` of the `m!`
permutations `ρ` place `a` and `b` within cyclic distance `s`. By `card_close_eq`, the number of
such permutations is the same for all the `m - 1` choices of `b ≠ a`. Their total is the number
of pairs `(ρ, b)` with `b ≠ a` and `cycDist m (ρ a) (ρ b) ≤ s`, which is at most `2 s m!` since
for every `ρ` at most `2 s` positions `ρ b ≠ ρ a` are within cyclic distance `s` of `ρ a`
(`card_near_le`). -/
theorem card_close_le {a b : Fin m} (hab : a ≠ b) (s : ℕ) :
    (m - 1) * (univ.filter fun ρ : Perm (Fin m) => cycDist m (ρ a) (ρ b) ≤ s).card ≤
      2 * s * m.factorial := by
  have h₁ : ∑ b' ∈ univ.erase a,
      (univ.filter fun ρ : Perm (Fin m) => cycDist m (ρ a) (ρ b') ≤ s).card =
        (m - 1) * (univ.filter fun ρ : Perm (Fin m) => cycDist m (ρ a) (ρ b) ≤ s).card := by
    rw [sum_congr rfl fun b' hb' => (card_close_eq hab.symm (ne_of_mem_erase hb') s).symm]
    simp [card_erase_of_mem]
  have h₂ : ∑ b' ∈ univ.erase a,
      (univ.filter fun ρ : Perm (Fin m) => cycDist m (ρ a) (ρ b') ≤ s).card =
        ∑ ρ : Perm (Fin m),
          ((univ.erase a).filter fun b' => cycDist m (ρ a) (ρ b') ≤ s).card := by
    simp only [card_filter]
    exact sum_comm
  have h₃ (ρ : Perm (Fin m)) :
      ((univ.erase a).filter fun b' => cycDist m (ρ a) (ρ b') ≤ s).card ≤ 2 * s := by
    refine le_trans ?_ (card_near_le (ρ a) s)
    apply card_le_card_of_injOn ρ
    · intro b' hb'
      simp only [coe_filter, mem_erase, mem_univ, and_true, Set.mem_ofPred_eq, true_and] at hb' ⊢
      exact ⟨fun h => hb'.1 (ρ.injective h), hb'.2⟩
    · exact ρ.injective.injOn
  calc (m - 1) * (univ.filter fun ρ : Perm (Fin m) => cycDist m (ρ a) (ρ b) ≤ s).card
      = ∑ ρ : Perm (Fin m),
          ((univ.erase a).filter fun b' => cycDist m (ρ a) (ρ b') ≤ s).card := by
        rw [← h₁, h₂]
    _ ≤ ∑ _ρ : Perm (Fin m), 2 * s := sum_le_sum fun ρ _ => h₃ ρ
    _ = 2 * s * m.factorial := by simp [Fintype.card_perm, mul_comm]

/-! ### Close pairs of a sequence of vertices -/

/-- The number of consecutive pairs `(x, y)` of the sequence `a, l₁, l₂, …, lₖ` whose positions
are within cyclic distance `s`, that is, which `H_ρ` joins by a path of at most `s` edges. -/
def closePairs (s : ℕ) (ρ : Perm (Fin m)) : Fin m → List (Fin m) → ℕ
  | _, [] => 0
  | a, b :: l => (if cycDist m (ρ a) (ρ b) ≤ s then 1 else 0) + closePairs s ρ b l

/-- The number `Y_ρ(π)` of cyclically consecutive pairs `(a, b)` of the sequence `π` whose
positions are within cyclic distance `s`: these pairs are `(z, π₁), (π₁, π₂), …, (πₖ₋₁, πₖ)`,
where `z = πₖ` is the last element. -/
def cyclicClosePairs (s : ℕ) (ρ : Perm (Fin m)) (π : List (Fin m)) : ℕ :=
  match π.getLast? with
  | none => 0
  | some z => closePairs s ρ z π

theorem sum_closePairs_le (s : ℕ) {a : Fin m} {l : List (Fin m)}
    (h : (a :: l).IsChain (· ≠ ·)) :
    (m - 1) * ∑ ρ : Perm (Fin m), closePairs s ρ a l ≤ l.length * (2 * s * m.factorial) := by
  induction l generalizing a with
  | nil => simp [closePairs]
  | cons b l ih =>
    rw [List.isChain_cons_cons] at h
    have h₁ := card_close_le h.1 s
    have h₂ := ih h.2
    simp only [closePairs, sum_add_distrib, sum_boole, Nat.cast_id, mul_add, List.length_cons,
      add_mul, one_mul]
    omega

/-- A closed walk around a list without repetitions never stays at the same point. -/
theorem isChain_ne_of_nodup {α : Type*} {a : α} {l : List α} (h : (a :: l).Nodup)
    (hl : l ≠ []) : (a :: (l ++ [a])).IsChain (· ≠ ·) := by
  have key (x : α) (l : List α) (hx : (x :: l).Nodup) (ha : a ∉ l) (hxa : l = [] → x ≠ a) :
      (x :: (l ++ [a])).IsChain (· ≠ ·) := by
    induction l generalizing x with
    | nil => simpa using hxa rfl
    | cons y l ih =>
      rw [List.cons_append, List.isChain_cons_cons]
      have hx' := List.nodup_cons.1 hx
      refine ⟨fun h => hx'.1 (h ▸ List.mem_cons_self), ih y hx'.2 ?_ ?_⟩
      · exact fun h => ha (List.mem_cons_of_mem _ h)
      · rintro rfl h
        exact ha (h ▸ List.mem_cons_self)
  exact key a l h (List.nodup_cons.1 h).1 fun h' => absurd h' hl

/-- **Counting close pairs.** For a sequence `π` of `k ≥ 2` distinct vertices,
`(m - 1) ∑_ρ Y_ρ(π) ≤ k · 2 s m!`: each of the `k` cyclically consecutive pairs of `π` consists
of distinct vertices and is close for at most `2 s m! / (m - 1)` permutations `ρ`
(`card_close_le`). -/
theorem sum_cyclicClosePairs_le (s : ℕ) {π : List (Fin m)} (hπ : π.Nodup)
    (h₂ : 2 ≤ π.length) :
    (m - 1) * ∑ ρ : Perm (Fin m), cyclicClosePairs s ρ π ≤ π.length * (2 * s * m.factorial) := by
  obtain ⟨l, z, rfl⟩ : ∃ l z, π = l ++ [z] := by
    rcases List.eq_nil_or_concat π with h | ⟨l, z, h⟩
    · simp [h] at h₂
    · exact ⟨l, z, by simpa using h⟩
  simp only [cyclicClosePairs, List.getLast?_concat]
  apply sum_closePairs_le
  have hl : l ≠ [] := by
    rintro rfl
    simp at h₂
  exact isChain_ne_of_nodup ((List.perm_append_singleton z l).nodup_iff.1 hπ) hl

end DeterministicInsertion.LowerBound
