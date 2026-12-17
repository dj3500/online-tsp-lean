module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.Topology.MetricSpace.Basic
public import DeterministicInsertion

/-!
# Proofs of the theorems stated in `Challenge`

This file proves the theorems stated in `Challenge`, from the paper

> Jakub Tarnawski. *A Constant-Competitive Algorithm for Online Metric TSP.*

using the formal development in `DeterministicInsertion`. The definitions `pathLength`,
`tourLength`, `linearLength`, `minDefect`, and `betaSquared` are repeated verbatim from
`Challenge`; the lemmas `pathLength_eq_pathFrom`, `tourLength_eq_listCycleLength`,
`linearLength_eq_extension`, `minDefect_eq_extension`, and `betaSquared_eq_extension` identify
them with the corresponding definitions of the development.

* `exists_constant_competitive_online_tsp`: the algorithm is `DeterministicInsertion.onlineTour`;
  its properties are `onlineTour_legal`, `onlineTour_perm`, `onlineTour_map`, and
  `onlineTour_competitive`, and the constant is `competitiveConstant`.
* `exists_competitive_online_array`: the algorithm is
  `DeterministicInsertion.Extension.arrayLayout q`, for the parameter `q` and the constant `C`
  given by `DeterministicInsertion.Extension.polynomial_array_online_tsp`, which proves the four
  properties in the vocabulary of the development (`Layout.Ordered`, `Layout.Fits`,
  `Layout.word`, and `Layout.relabel`). That theorem also proves that the exact rational
  implementation `binaryArray` computes the same layouts, with the polynomial bit-operation
  bound `arrayPrefixWork_polynomial`; this part is not used here.
* `david_schul_without_doubling`: the constant is
  `DeterministicInsertion.Extension.davidSchulConstant a p`, for a natural number `a` with
  `A ≤ (3 / 2) ^ a` chosen from `A` alone, and the bound is
  `DeterministicInsertion.Extension.david_schul_explicit`. Since this constant is chosen before
  the space and the families, the statement is uniform, as is
  `DeterministicInsertion.Extension.david_schul_without_doubling` in the development.
* `randomized_lower_bound` and `no_randomized_competitive_below_two`: these are
  `DeterministicInsertion.LowerBound.randomized_lower_bound` and
  `DeterministicInsertion.LowerBound.no_randomized_competitive_below_two`, which state the
  properties 1–3 of every deterministic algorithm `A ω` as
  `DeterministicInsertion.LowerBound.IsOnlineAlgorithm (A ω)` and measure tours with
  `DeterministicInsertion.listCycleLength`. The metric space of `randomized_lower_bound` is
  `DeterministicInsertion.LowerBound.Point m ρ`, for a permutation `ρ` of `Fin m` describing a
  Hamiltonian cycle `H_ρ` on `m` vertices: its points are the vertices and the midpoints of the
  edges of `H_ρ`. The input is `DeterministicInsertion.LowerBound.input ρ` (the vertices, then
  the midpoints), and the shortest tour is `DeterministicInsertion.LowerBound.cycleTour ρ`, along
  `H_ρ`.
* `randomized_array_space_lower_bound`: this is
  `DeterministicInsertion.LowerBound.randomized_array_space_lower_bound`, which measures paths
  with `DeterministicInsertion.LowerBound.spaceLinearLength`; the lemma
  `linearLength_eq_spaceLinearLength` identifies it with `linearLength`. The bad input is built
  in `DeterministicInsertion.LowerBound.ArraySpace` from the construction of Azar, Panigrahi and
  Vardi, with an adversary that decides by expected values; this gives at most `n - 2` distinct
  requests (`DeterministicInsertion.LowerBound.randomized_array_space_lower_bound_prefix`), and
  new requests between the smallest and the largest of them pad it to exactly `n` requests.

The algorithms of the development take decidable equality on the metric space as an instance
argument; here it is supplied by `Classical.decEq`.
-/

@[expose] public section

namespace OnlineTSP

universe u v

/-- The length of the path that starts at `a` and then visits the points of `l` in order, that
is, the sum of the distances between consecutive points. -/
noncomputable def pathLength {β : Type u} [PseudoMetricSpace β] (a : β) : List β → ℝ
  | [] => 0
  | b :: l => dist a b + pathLength b l

/-- The length of the closed tour that visits the points of `l` in order and then returns from
the last point to the first. The empty tour has length `0`. -/
noncomputable def tourLength {β : Type u} [PseudoMetricSpace β] : List β → ℝ
  | [] => 0
  | a :: l => pathLength a (l ++ [a])

theorem pathLength_eq_pathFrom {β : Type u} [MetricSpace β] (a : β) (l : List β) :
    pathLength a l = DeterministicInsertion.pathFrom a l := by
  induction l generalizing a with
  | nil => simp [pathLength, DeterministicInsertion.pathFrom]
  | cons b l ih => simp [pathLength, DeterministicInsertion.pathFrom, ih]

theorem tourLength_eq_listCycleLength {β : Type u} [MetricSpace β] (l : List β) :
    tourLength l = DeterministicInsertion.listCycleLength l := by
  cases l with
  | nil => simp [tourLength, DeterministicInsertion.listCycleLength]
  | cons a l => simp [tourLength, DeterministicInsertion.listCycleLength, pathLength_eq_pathFrom]

theorem exists_constant_competitive_online_tsp :
    ∃ C : ℝ, 0 < C ∧ C < 5 * 10 ^ 24 ∧
      ∃ A : ∀ {β : Type u} [MetricSpace β], List β → List β,
        (∀ {β : Type u} [MetricSpace β] (xs : List β) (x : β),
          ∃ l r, A xs = l ++ r ∧ A (xs ++ [x]) = l ++ x :: r) ∧
        (∀ {β : Type u} [MetricSpace β] (xs : List β), (A xs).Perm xs) ∧
        (∀ {β γ : Type u} [MetricSpace β] [MetricSpace γ] (f : β → γ) (xs : List β),
          (∀ a ∈ xs, ∀ b ∈ xs, dist (f a) (f b) = dist a b) → A (xs.map f) = (A xs).map f) ∧
        (∀ {β : Type u} [MetricSpace β] (xs t : List β), t.Perm xs →
          tourLength (A xs) ≤ C * tourLength t) := by
  refine ⟨DeterministicInsertion.competitiveConstant, DeterministicInsertion.competitiveConstant_pos,
    ?_, fun {β} _ xs => @DeterministicInsertion.onlineTour β _ (Classical.decEq β) xs,
    ?_, ?_, ?_, ?_⟩
  · norm_num [DeterministicInsertion.competitiveConstant, DeterministicInsertion.sourceConstant,
      DeterministicInsertion.exceptionalConstant, DeterministicInsertion.ε]
  · intro β _ xs x
    exact @DeterministicInsertion.onlineTour_legal β _ (Classical.decEq β) xs x
  · intro β _ xs
    exact @DeterministicInsertion.onlineTour_perm β _ (Classical.decEq β) xs
  · intro β γ _ _ f xs hf
    exact @DeterministicInsertion.onlineTour_map β γ _ _ (Classical.decEq β) (Classical.decEq γ)
      f xs hf
  · intro β _ xs t ht
    rw [tourLength_eq_listCycleLength, tourLength_eq_listCycleLength]
    exact @DeterministicInsertion.onlineTour_competitive β _ (Classical.decEq β) xs t ht

/-- The length of the path that visits the points of `l` in order, that is, the sum of the
distances between consecutive points. Unlike `tourLength`, it does not return from the last point
to the first. A list with at most one point has length `0`. -/
noncomputable def linearLength {β : Type u} [PseudoMetricSpace β] : List β → ℝ
  | [] => 0
  | a :: l => pathLength a l

theorem linearLength_eq_extension {β : Type u} [MetricSpace β] (l : List β) :
    linearLength l = DeterministicInsertion.Extension.linearLength l := by
  cases l with
  | nil => rfl
  | cons a l => exact pathLength_eq_pathFrom a l

theorem exists_competitive_online_array {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧
      ∃ A : ∀ {β : Type u} [MetricSpace β], ℕ → List β → List (ℕ × β),
        (∀ {β : Type u} [MetricSpace β] (n : ℕ) (xs : List β) (x : β), xs.length < n →
          ∃ c : ℕ, c ∉ (A n xs).map Prod.fst ∧ (A n (xs ++ [x])).Perm ((c, x) :: A n xs)) ∧
        (∀ {β : Type u} [MetricSpace β] (n : ℕ) (xs : List β), 0 < n → xs.length ≤ n →
          (A n xs).Pairwise (fun a b => a.1 < b.1) ∧
            (∀ a ∈ A n xs, a.1 < ⌊(n : ℝ) ^ (1 + δ)⌋₊) ∧ ((A n xs).map Prod.snd).Perm xs) ∧
        (∀ {β γ : Type u} [MetricSpace β] [MetricSpace γ] (f : β → γ) (n : ℕ) (xs : List β),
          (∀ a ∈ xs, ∀ b ∈ xs, dist (f a) (f b) = dist a b) →
            A n (xs.map f) = (A n xs).map (fun a => (a.1, f a.2))) ∧
        (∀ {β : Type u} [MetricSpace β] (n : ℕ) (xs t : List β), 0 < n → xs.length ≤ n →
          t.Perm xs → linearLength ((A n xs).map Prod.snd) ≤ C * linearLength t) := by
  obtain ⟨q, C, -, hC, hwrite, hvalid, hmap, -⟩ :=
    DeterministicInsertion.Extension.polynomial_array_online_tsp.{u} hδ
  refine ⟨C, hC, fun {β} _ n xs =>
    @DeterministicInsertion.Extension.arrayLayout β _ (Classical.decEq β) q n xs, ?_, ?_, ?_, ?_⟩
  · intro β _ n xs x hlen
    exact @hwrite β _ (Classical.decEq β) n xs x hlen
  · intro β _ n xs hn hlen
    obtain ⟨hord, hfits, hperm, -⟩ := @hvalid β _ (Classical.decEq β) n xs hn hlen
    exact ⟨hord, hfits, hperm⟩
  · intro β γ _ _ f n xs hf
    exact @hmap β γ _ _ (Classical.decEq β) (Classical.decEq γ) n xs f hf
  · intro β _ n xs t hn hlen ht
    rw [linearLength_eq_extension, linearLength_eq_extension]
    exact (@hvalid β _ (Classical.decEq β) n xs hn hlen).2.2.2 t ht

/-- The *triangle defect* of three points `x`, `y`, `z`, in the sense of David and Schul: the sum
of the two shorter side lengths of the triangle `x y z` minus the longest one. It is written as
the minimum of `d(a, b) + d(b, c) - d(a, c)` over the three rotations `(a, b, c)` of `(x, y, z)`,
that is, over the three choices of the middle point `b`. It is nonnegative, and it is `0` exactly
when one of the three points lies between the other two, in the sense that the triangle
inequality for the longest side is an equality. -/
noncomputable def minDefect {Y : Type u} [MetricSpace Y] (x y z : Y) : ℝ :=
  min (dist x y + dist y z - dist x z)
    (min (dist y z + dist z x - dist y x) (dist z x + dist x y - dist z y))

/-- The square `β∞(B) ^ 2` of the `β`-number of David and Schul of the closed ball `B` with
center `z` and radius `s`: the supremum of `minDefect x y w` over all points `x`, `y`, `w` of `B`,
divided by `s`. By the triangle inequality every such defect is at most `2 * s`, so for `s > 0`
this is the least upper bound of a nonempty bounded set of reals, and `betaSquared z s` lies
between `0` and `2`. -/
noncomputable def betaSquared {Y : Type u} [MetricSpace Y] (z : Y) (s : ℝ) : ℝ :=
  sSup {d | ∃ x ∈ Metric.closedBall z s, ∃ y ∈ Metric.closedBall z s,
    ∃ w ∈ Metric.closedBall z s, d = minDefect x y w} / s

theorem minDefect_eq_extension {Y : Type u} [MetricSpace Y] (x y z : Y) :
    minDefect x y z = DeterministicInsertion.Extension.minDefect x y z :=
  rfl

theorem betaSquared_eq_extension {Y : Type u} [MetricSpace Y] (z : Y) (s : ℝ) :
    betaSquared z s = DeterministicInsertion.Extension.betaSquared z s := by
  simp only [betaSquared, DeterministicInsertion.Extension.betaSquared,
    DeterministicInsertion.Extension.ballDefects, minDefect_eq_extension]

open scoped MeasureTheory in
theorem david_schul_without_doubling {A p : ℝ} (hA : 1 ≤ A) (hp : 2 < p) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Y : Type u} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y],
        IsPreconnected (Set.univ : Set Y) →
        ∀ X : ℤ → Set Y, (∀ i, (X i).Pairwise fun z w => (2 : ℝ) ^ (-i) ≤ dist z w) →
          (∑' q : {q : ℤ × Y // q.2 ∈ X q.1},
            ENNReal.ofReal (betaSquared q.1.2 (A * (2 : ℝ) ^ (-q.1.1)) ^ (p / 2) *
              (A * (2 : ℝ) ^ (-q.1.1)))) ≤
            ENNReal.ofReal C * μH[1] (Set.univ : Set Y) := by
  have hA₀ : 0 < A := zero_lt_one.trans_le hA
  -- The constant depends only on `A` and `p`: it is fixed before the space and the families.
  obtain ⟨a, ha⟩ : ∃ a : ℕ, A ≤ DeterministicInsertion.scale a :=
    ⟨(DeterministicInsertion.roundUp A hA₀).toNat,
      (DeterministicInsertion.roundUp_spec A hA₀).2.trans
        (DeterministicInsertion.scale_strictMono.monotone (Int.self_le_toNat _))⟩
  refine ⟨DeterministicInsertion.Extension.davidSchulConstant a p,
    DeterministicInsertion.Extension.davidSchulConstant_pos a hp, ?_⟩
  intro Y _ _ _ hY X hsep
  simpa only [betaSquared_eq_extension, DeterministicInsertion.Extension.ballRadius] using
    DeterministicInsertion.Extension.david_schul_explicit hY hA hp X hsep a ha

open MeasureTheory in
theorem randomized_lower_bound {m : ℕ} (hm : 4 ≤ m)
    {Ω : Type v} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : Ω → ∀ {β : Type u} [MetricSpace β], List β → List β)
    (legal : ∀ (ω : Ω) {β : Type u} [MetricSpace β] (xs : List β) (x : β),
      ∃ l r, A ω xs = l ++ r ∧ A ω (xs ++ [x]) = l ++ x :: r)
    (perm : ∀ (ω : Ω) {β : Type u} [MetricSpace β] (xs : List β), (A ω xs).Perm xs)
    (only_distances : ∀ (ω : Ω) {β γ : Type u} [MetricSpace β] [MetricSpace γ] (f : β → γ)
      (xs : List β), (∀ a ∈ xs, ∀ b ∈ xs, dist (f a) (f b) = dist a b) →
        A ω (xs.map f) = (A ω xs).map f)
    (measurable : ∀ {β : Type u} [MetricSpace β] (xs : List β),
      Measurable fun ω => tourLength (A ω xs)) :
    ∃ (β : Type u) (_ : MetricSpace β) (xs t : List β), xs.length = 2 * m ∧ xs.Nodup ∧
      (∀ a ∈ xs, ∀ b ∈ xs, a ≠ b → dist a b ∈ ({1 / 2, 1, 3 / 2, 2} : Set ℝ)) ∧
      t.Perm xs ∧ tourLength t = m ∧
      (∀ t' : List β, t'.Perm xs → tourLength t ≤ tourLength t') ∧
      (2 - 3 / Real.sqrt m - 4 / m) * tourLength t ≤ ∫ ω, tourLength (A ω xs) ∂μ := by
  obtain ⟨β, _, xs, t, hlen, hnodup, hdist, ht, htour, hopt, hE⟩ :=
    DeterministicInsertion.LowerBound.randomized_lower_bound hm μ A
      (fun ω => ⟨legal ω, perm ω, only_distances ω⟩)
      (fun xs => by simpa only [tourLength_eq_listCycleLength] using measurable xs)
  refine ⟨β, inferInstance, xs, t, hlen, hnodup, hdist, ht, ?_, ?_, ?_⟩
  · rw [tourLength_eq_listCycleLength, htour]
  · intro t' ht'
    rw [tourLength_eq_listCycleLength, tourLength_eq_listCycleLength]
    exact hopt t' ht'
  · simpa only [tourLength_eq_listCycleLength] using hE

open MeasureTheory in
theorem no_randomized_competitive_below_two {C : ℝ} (hC : C < 2)
    {Ω : Type v} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : Ω → ∀ {β : Type u} [MetricSpace β], List β → List β)
    (legal : ∀ (ω : Ω) {β : Type u} [MetricSpace β] (xs : List β) (x : β),
      ∃ l r, A ω xs = l ++ r ∧ A ω (xs ++ [x]) = l ++ x :: r)
    (perm : ∀ (ω : Ω) {β : Type u} [MetricSpace β] (xs : List β), (A ω xs).Perm xs)
    (only_distances : ∀ (ω : Ω) {β γ : Type u} [MetricSpace β] [MetricSpace γ] (f : β → γ)
      (xs : List β), (∀ a ∈ xs, ∀ b ∈ xs, dist (f a) (f b) = dist a b) →
        A ω (xs.map f) = (A ω xs).map f)
    (measurable : ∀ {β : Type u} [MetricSpace β] (xs : List β),
      Measurable fun ω => tourLength (A ω xs)) :
    ∃ (β : Type u) (_ : MetricSpace β) (xs t : List β), t.Perm xs ∧
      C * tourLength t < ∫ ω, tourLength (A ω xs) ∂μ := by
  obtain ⟨β, _, xs, t, ht, hE⟩ :=
    DeterministicInsertion.LowerBound.no_randomized_competitive_below_two hC μ A
      (fun ω => ⟨legal ω, perm ω, only_distances ω⟩)
      (fun xs => by simpa only [tourLength_eq_listCycleLength] using measurable xs)
  exact ⟨β, inferInstance, xs, t, ht, by simpa only [tourLength_eq_listCycleLength] using hE⟩

theorem pathLength_eq_spacePathLength (a : ℝ) (l : List ℝ) :
    pathLength a l = DeterministicInsertion.LowerBound.spacePathLength a l := by
  induction l generalizing a with
  | nil => rfl
  | cons b l ih => simp only [pathLength, DeterministicInsertion.LowerBound.spacePathLength, ih]

theorem linearLength_eq_spaceLinearLength (l : List ℝ) :
    linearLength l = DeterministicInsertion.LowerBound.spaceLinearLength l := by
  cases l with
  | nil => rfl
  | cons a l => exact pathLength_eq_spacePathLength a l

open MeasureTheory in
theorem randomized_array_space_lower_bound {c : ℝ} (hc : 1 ≤ c) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀,
      ∀ {Ω : Type v} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (A : Ω → List ℝ → List (ℕ × ℝ)),
        (∀ (ω : Ω) (xs : List ℝ) (x : ℝ), xs.length < n →
          ∃ k : ℕ, k ∉ (A ω xs).map Prod.fst ∧ (A ω (xs ++ [x])).Perm ((k, x) :: A ω xs)) →
        (∀ (ω : Ω) (xs : List ℝ), xs.length ≤ n →
          (A ω xs).Pairwise (fun a b => a.1 < b.1) ∧
          (∀ a ∈ A ω xs, (a.1 : ℝ) < (n : ℝ) ^ (1 + 1 / (32 * c + 3))) ∧
          ((A ω xs).map Prod.snd).Perm xs) →
        (∀ (xs : List ℝ) (L : List (ℕ × ℝ)), MeasurableSet {ω | A ω xs = L}) →
        ∃ xs t : List ℝ, xs.length = n ∧ xs.Nodup ∧ (∀ x ∈ xs, 0 ≤ x ∧ x ≤ 1) ∧ t.Perm xs ∧
          c * linearLength t < ∫ ω, linearLength ((A ω xs).map Prod.snd) ∂μ := by
  obtain ⟨n₀, h⟩ := DeterministicInsertion.LowerBound.randomized_array_space_lower_bound hc
  refine ⟨n₀, ?_⟩
  intro n hn Ω _ μ _ A hw hf hm
  obtain ⟨xs, t, hl, hnd, h01, ht, hE⟩ := h n hn μ A hw hf hm
  exact ⟨xs, t, hl, hnd, h01, ht, by simpa only [linearLength_eq_spaceLinearLength] using hE⟩

end OnlineTSP
