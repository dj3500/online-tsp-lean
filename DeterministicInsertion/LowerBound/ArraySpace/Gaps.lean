module

public import Mathlib.Data.List.Chain
public import Mathlib.Data.List.Infix
public import Mathlib.Data.List.Sort
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Paths and sums over gaps

This file contains the list combinatorics of the lower bound for online metric TSP in the array
model (`DeterministicInsertion.LowerBound.randomized_array_space_lower_bound`).

* `spacePathLength` and `spaceLinearLength` are the lengths of paths, defined by the same
  recursion as `OnlineTSP.pathLength` and `OnlineTSP.linearLength` in `Challenge.lean`.
* For a list `l`, a *gap* is a pair `(a, b)` of consecutive entries of `l`, and `gapSum F l` is
  the sum of `F a b` over the gaps `(a, b)` of `l`. All the quantities of the proof (lengths of
  paths, numbers of gaps of various kinds, total lengths of some of the gaps) are such sums.
* `gapSum_filter_le` compares the gaps of a list `l` with the gaps of the sublist
  `l.filter old` of its *old* entries: if every gap of `l` has `F ≥ 0`, and every gap `(a, b)`
  of `l.filter old`, which `l` subdivides by its *new* entries `m` into the gaps of the block
  `a, m, b`, satisfies `F₀ a b ≤ gapSum F (a :: (m ++ [b]))`, then
  `gapSum F₀ (l.filter old) ≤ gapSum F l`.
* `countP_sub_one_le_gapSum` and `gapSum_le_countP_sub_one` count gaps with marked endpoints:
  if `q` entries of `l` are marked, then at least `q - 1` gaps of `l` have a marked left endpoint,
  and at most `q - 1` gaps of `l` have two marked endpoints.
* `spaceLinearLength_le_of_sorted`: a sorted list of reals in `[0, D]` is a path of length at
  most `D`.
-/

@[expose] public section

namespace DeterministicInsertion.LowerBound

/-! ### Lengths of paths -/

/-- The length of the path that starts at `a` and then visits the points of `l` in order, that
is, the sum of the distances between consecutive points. This is the same recursion as
`OnlineTSP.pathLength` in `Challenge.lean`. -/
noncomputable def spacePathLength {β : Type*} [PseudoMetricSpace β] (a : β) : List β → ℝ
  | [] => 0
  | b :: l => dist a b + spacePathLength b l

/-- The length of the path that visits the points of `l` in order. A list with at most one point
has length `0`. This is the same recursion as `OnlineTSP.linearLength` in `Challenge.lean`. -/
noncomputable def spaceLinearLength {β : Type*} [PseudoMetricSpace β] : List β → ℝ
  | [] => 0
  | a :: l => spacePathLength a l

/-- A path through points of `[0, D]` that visits them in increasing order has length at most
`D - a`, where `a` is its first point: its length is the difference of its last and first
points. -/
theorem spacePathLength_le_of_sorted {D : ℝ} :
    ∀ (l : List ℝ) (a : ℝ), (a :: l).Pairwise (· ≤ ·) → (∀ x ∈ a :: l, x ≤ D) →
      spacePathLength a l ≤ D - a
  | [], a, _, hD => by
    simp only [spacePathLength]
    linarith [hD a List.mem_cons_self]
  | b :: l, a, hs, hD => by
    simp only [spacePathLength]
    have hab : a ≤ b := List.rel_of_pairwise_cons hs List.mem_cons_self
    have ih := spacePathLength_le_of_sorted l b (List.Pairwise.of_cons hs)
      fun x hx => hD x (List.mem_cons_of_mem a hx)
    rw [Real.dist_eq, abs_of_nonpos (by linarith)]
    linarith

/-- **A sorted list is a short path.** The points of a list of reals in `[0, D]`, visited in
increasing order, form a path of length at most `D`. -/
theorem spaceLinearLength_le_of_sorted {D : ℝ} (hD₀ : 0 ≤ D) {l : List ℝ}
    (hs : l.Pairwise (· ≤ ·)) (h₀ : ∀ x ∈ l, 0 ≤ x) (hD : ∀ x ∈ l, x ≤ D) :
    spaceLinearLength l ≤ D := by
  cases l with
  | nil => simpa [spaceLinearLength] using hD₀
  | cons a l =>
    simp only [spaceLinearLength]
    linarith [spacePathLength_le_of_sorted l a hs hD, h₀ a List.mem_cons_self]

namespace ArraySpace

variable {α : Type*}

/-! ### Sums over gaps -/

/-- `gapSum F l` is the sum of `F a b` over the *gaps* `(a, b)` of `l`, that is, over the pairs
of consecutive entries of `l`. -/
noncomputable def gapSum (F : α → α → ℝ) : List α → ℝ
  | a :: b :: l => F a b + gapSum F (b :: l)
  | _ => 0

variable (F G : α → α → ℝ)

@[simp] theorem gapSum_nil : gapSum F [] = 0 := rfl

@[simp] theorem gapSum_singleton (a : α) : gapSum F [a] = 0 := rfl

@[simp] theorem gapSum_cons_cons (a b : α) (l : List α) :
    gapSum F (a :: b :: l) = F a b + gapSum F (b :: l) := rfl

/-- Sums over gaps are additive in the summand. -/
theorem gapSum_add (l : List α) :
    gapSum (fun a b => F a b + G a b) l = gapSum F l + gapSum G l := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases l with
    | nil => simp
    | cons b l => simp only [gapSum_cons_cons] at ih ⊢; rw [ih]; ring

/-- Sums over gaps commute with differences of summands. -/
theorem gapSum_sub (l : List α) :
    gapSum (fun a b => F a b - G a b) l = gapSum F l - gapSum G l := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases l with
    | nil => simp
    | cons b l => simp only [gapSum_cons_cons] at ih ⊢; rw [ih]; ring

/-- Sums over gaps commute with multiplication by a constant. -/
theorem gapSum_const_mul (r : ℝ) (l : List α) :
    gapSum (fun a b => r * F a b) l = r * gapSum F l := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases l with
    | nil => simp
    | cons b l => simp only [gapSum_cons_cons] at ih ⊢; rw [ih]; ring

variable {F G}

/-- Sums over gaps are monotone in the summand, compared gap by gap. -/
theorem gapSum_mono {l : List α} (h : l.IsChain fun a b => F a b ≤ G a b) :
    gapSum F l ≤ gapSum G l := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases l with
    | nil => simp
    | cons b l =>
      rw [List.isChain_cons_cons] at h
      simp only [gapSum_cons_cons]
      linarith [ih h.2, h.1]

/-- A sum over gaps with nonnegative terms is nonnegative. -/
theorem gapSum_nonneg {l : List α} (h : l.IsChain fun a b => 0 ≤ F a b) : 0 ≤ gapSum F l := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases l with
    | nil => simp
    | cons b l =>
      rw [List.isChain_cons_cons] at h
      simp only [gapSum_cons_cons]
      linarith [ih h.2, h.1]

/-- Adding an entry in front of a list adds one gap; if it has `F ≥ 0`, the sum over the gaps does
not decrease. -/
theorem gapSum_le_gapSum_cons {a : α} {l : List α} (h : (a :: l).IsChain fun x y => 0 ≤ F x y) :
    gapSum F l ≤ gapSum F (a :: l) := by
  cases l with
  | nil => simp
  | cons b l =>
    rw [List.isChain_cons_cons] at h
    simp only [gapSum_cons_cons]
    linarith [h.1]

/-- Cutting a list at an entry `a` splits its gaps into the gaps up to `a` and the gaps from
`a` on. -/
theorem gapSum_append_cons (l₁ : List α) (a : α) (l₂ : List α) :
    gapSum F (l₁ ++ a :: l₂) = gapSum F (l₁ ++ [a]) + gapSum F (a :: l₂) := by
  induction l₁ with
  | nil => simp
  | cons x l₁ ih =>
    cases l₁ with
    | nil => simp
    | cons y l₁ =>
      simp only [List.cons_append, gapSum_cons_cons] at ih ⊢
      rw [ih]
      ring

/-! ### Counting gaps with marked endpoints -/

/-- **Gaps with a marked left endpoint.** If `q` entries of `l` are marked by `p`, then at least
`q - 1` gaps of `l` have a marked left endpoint, since every marked entry other than the last
entry of `l` is the left endpoint of a gap. Hence `gapSum G l ≥ q - 1` whenever every gap with a
marked left endpoint has `G ≥ 1` and every other gap has `G ≥ 0`. -/
theorem countP_sub_one_le_gapSum (p : α → Bool)
    (hG : ∀ a b, (if p a then 1 else 0 : ℝ) ≤ G a b) (l : List α) :
    (l.countP p : ℝ) - 1 ≤ gapSum G l := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases l with
    | nil =>
      simp only [List.countP_singleton, gapSum_singleton]
      split <;> norm_num
    | cons b l =>
      simp only [gapSum_cons_cons]
      have h₁ := hG a b
      rw [List.countP_cons]
      push_cast
      split_ifs at h₁ ⊢ <;> linarith

/-- **Gaps with two marked endpoints.** If `q` entries of `l` are marked by `p`, then at most
`q - 1` gaps of `l` have two marked endpoints (and none if `q = 0`), since such a gap is
determined by its right endpoint, which is a marked entry other than the first marked entry.
Hence `gapSum G l ≤ q - 1` (in truncated subtraction) whenever every gap with two marked
endpoints has `G ≤ 1` and every other gap has `G ≤ 0`. -/
theorem gapSum_le_countP_sub_one (p : α → Bool)
    (hG : ∀ a b, G a b ≤ if p a ∧ p b then 1 else 0) (l : List α) :
    gapSum G l ≤ ((l.countP p - 1 : ℕ) : ℝ) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases l with
    | nil => simp
    | cons b l =>
      simp only [gapSum_cons_cons]
      have h₁ := hG a b
      by_cases hab : p a = true ∧ p b = true
      · rw [ite_eq_left hab] at h₁
        have hb : 1 ≤ (b :: l).countP p := by
          rw [List.countP_cons_of_pos hab.2]
          omega
        have : (a :: b :: l).countP p - 1 = ((b :: l).countP p - 1) + 1 := by
          rw [List.countP_cons_of_pos hab.1]
          omega
        rw [this]
        push_cast
        linarith
      · rw [ite_eq_right hab] at h₁
        have : (b :: l).countP p - 1 ≤ (a :: b :: l).countP p - 1 := by
          rw [List.countP_cons (l := b :: l)]
          omega
        have h₂ : (((b :: l).countP p - 1 : ℕ) : ℝ) ≤ (((a :: b :: l).countP p - 1 : ℕ) : ℝ) := by
          exact_mod_cast this
        linarith

/-! ### Gaps of a sublist -/

/-- The induction behind `gapSum_filter_le`: if `x` is old and the entries of `m` are new, then
the gaps of `x :: (m ++ l)` dominate the gaps of `x :: l.filter old`. -/
theorem gapSum_filter_le_aux (old : α → Bool) (F F₀ : α → α → ℝ) :
    ∀ (l : List α) (x : α) (m : List α), old x = true → (∀ z ∈ m, old z = false) →
      (x :: (m ++ l)).IsChain (fun a b => 0 ≤ F a b) →
      (∀ a b m', a :: (m' ++ [b]) <:+: x :: (m ++ l) → old a = true → old b = true →
        (∀ z ∈ m', old z = false) → F₀ a b ≤ gapSum F (a :: (m' ++ [b]))) →
      gapSum F₀ (x :: l.filter old) ≤ gapSum F (x :: (m ++ l))
  | [], x, m, _, _, h₁, _ => by
    simpa using gapSum_nonneg (by simpa using h₁)
  | y :: l, x, m, hx, hm, h₁, h₂ => by
    by_cases hy : old y = true
    · rw [List.filter_cons_of_pos hy, gapSum_cons_cons]
      have hsplit : x :: (m ++ y :: l) = (x :: m) ++ y :: l := rfl
      rw [hsplit, gapSum_append_cons]
      have e₁ : F₀ x y ≤ gapSum F (x :: m ++ [y]) :=
        h₂ x y m (List.IsPrefix.isInfix ⟨l, by simp⟩) hx hy hm
      have hinf : y :: l <:+: x :: (m ++ y :: l) := List.IsSuffix.isInfix ⟨x :: m, by simp⟩
      have e₂ : gapSum F₀ (y :: l.filter old) ≤ gapSum F (y :: l) := by
        simpa using gapSum_filter_le_aux old F F₀ l y [] hy (by simp)
          (by simpa using h₁.infix hinf)
          (fun a b m' h ha hb hm' =>
            h₂ a b m' ((show a :: (m' ++ [b]) <:+: y :: l by simpa using h).trans hinf) ha hb hm')
      linarith
    · rw [List.filter_cons_of_neg hy]
      have hm' : ∀ z ∈ m ++ [y], old z = false := by
        intro z hz
        rcases List.mem_append.1 hz with hz | hz
        · exact hm z hz
        · rw [List.mem_singleton.1 hz]
          simpa using hy
      simpa using gapSum_filter_le_aux old F F₀ l x (m ++ [y]) hx hm' (by simpa using h₁)
        (by simpa using h₂)

/-- **Gaps of a sublist.** Let `old` mark some entries of `l` as *old*, and call the others
*new*. Every gap `(a, b)` of the list `l.filter old` of the old entries is subdivided in `l` by
the new entries `m` between `a` and `b` into the gaps of the block `a, m, b`. Suppose that every
gap of `l` has `F ≥ 0`, and that every such block satisfies
`F₀ a b ≤ gapSum F (a :: (m ++ [b]))`. Then `gapSum F₀ (l.filter old) ≤ gapSum F l`: each gap of
`l.filter old` is paid for by its own block, and the remaining gaps of `l` (before the first or
after the last old entry) have `F ≥ 0`. -/
theorem gapSum_filter_le (old : α → Bool) {F F₀ : α → α → ℝ} {l : List α}
    (h₁ : l.IsChain fun a b => 0 ≤ F a b)
    (h₂ : ∀ a b m, a :: (m ++ [b]) <:+: l → old a = true → old b = true →
      (∀ z ∈ m, old z = false) → F₀ a b ≤ gapSum F (a :: (m ++ [b]))) :
    gapSum F₀ (l.filter old) ≤ gapSum F l := by
  induction l with
  | nil => simp
  | cons y l ih =>
    by_cases hy : old y = true
    · rw [List.filter_cons_of_pos hy]
      simpa using gapSum_filter_le_aux old F F₀ l y [] hy (by simp) (by simpa using h₁)
        (by simpa using h₂)
    · rw [List.filter_cons_of_neg hy]
      have hl : l <:+: y :: l := (List.suffix_cons y l).isInfix
      exact (ih (h₁.infix hl) fun a b m h ha hb hm => h₂ a b m (h.trans hl) ha hb hm).trans
        (gapSum_le_gapSum_cons h₁)

end ArraySpace

end DeterministicInsertion.LowerBound
