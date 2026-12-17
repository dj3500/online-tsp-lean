module

public import DeterministicInsertion.LowerBound.Arcs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# No randomized online algorithm is better than `2`-competitive

This file proves Theorem `thm:lower` of the paper: for `m ≥ 4` and every randomized online algorithm
there is an input of `2 m` requests, with all distances in `{1/2, 1, 3/2, 2}` and a shortest tour
of length `m`, on which the expected length of the final tour of the algorithm is at least
`(2 - 3 / √m - 4 / m) m` (`randomized_lower_bound`). Hence no randomized online algorithm is
`C`-competitive for any `C < 2` (`no_randomized_competitive_below_two`), and in particular no
deterministic one (`no_deterministic_competitive_below_two`).

The inputs are the spaces `Point m ρ` of `LowerBound/Space.lean`, one for every Hamiltonian cycle
`H_ρ` of the vertices `Fin m`. The input `input ρ` first lists the `m` vertices, which are at
distance `1` from each other in every instance, and then the `m` midpoints of the edges of
`H_ρ`. The proof follows Yao's principle: we bound the *average* over the `m!` permutations `ρ`
of the length of the tour of every deterministic online algorithm `A`
(`sum_listCycleLength_ge`), and then average over the random choices of a randomized algorithm.

* **Online** (`tour_vertices_eq`, `filterMap_vertices`). When the vertices have arrived, the
  algorithm has seen only pairwise distances `1`, so its tour of them is the same for every `ρ`:
  the identity map on labels between the instances of `ρ` and `ρ'` (`Point.recast`) preserves
  the distances between the vertices, and the algorithm only uses distances.
* **Order kept** (`filterMap_vertices_append`). Each midpoint is then inserted at one position of
  the tour, so the vertices remain in the same order. Hence the sequence `π` of the vertices in
  the final tour `A (input ρ)` is the same for all `ρ` (`filterMap_input_eq`).
* **Tour bound** (`tour_bound`, in `LowerBound/Arcs.lean`). For every natural number `s ≥ 1`, the
  final tour has length at least `2 m - m / s - Y_ρ(π)`, where `Y_ρ(π)` is the number of
  cyclically consecutive pairs `(a, b)` of `π` that `H_ρ` joins by a path of at most `s` edges.
* **Counting** (`sum_cyclicClosePairs_le`, in `LowerBound/Cycle.lean`). Since `π` does not depend
  on `ρ`, the sum of `Y_ρ(π)` over all `ρ` is at most `m · 2 s m! / (m - 1)`.
* **Arithmetic** (`lower_bound_arith`). With `s = ⌈√m⌉`, `m / s ≤ √m` and
  `2 s m / (m - 1) ≤ 2 √m + 4` for `m ≥ 4`, so the sum of the lengths of the final tours over all
  `ρ` is at least `m! (2 m - 3 √m - 4)`.
* **Averaging** (`randomized_lower_bound`). For a randomized algorithm, this holds for every
  outcome `ω`. The tour lengths are measurable and bounded, hence integrable, so the expectation
  of the sum over `ρ` is the sum of the expectations, and for some `ρ` the expected length is at
  least `2 m - 3 √m - 4 = (2 - 3 / √m - 4 / m) m`. The tour along the subdivided cycle `H_ρ` has
  length `m`, and no tour is shorter.
-/

@[expose] public section

open Equiv MeasureTheory

namespace DeterministicInsertion.LowerBound

open Point

universe u v

/-- A *deterministic online algorithm* for online metric TSP with arbitrary insertions: a
function `A` from the list of requests received so far, in order of arrival, to the current tour,
defined uniformly for all metric spaces in the universe `u`, with the following properties.

1. *Legal insertions* (`legal`): when a new request `x` arrives, the new tour is obtained from
   the previous one by inserting `x` at one position.
2. *Every request is visited* (`perm`): the tour `A xs` is a permutation of `xs`.
3. *Only distances are used* (`only_distances`): relabeling the requests by a map that preserves
   the distances between them relabels the tour in the same way. -/
structure IsOnlineAlgorithm (A : ∀ {β : Type u} [MetricSpace β], List β → List β) : Prop where
  legal : ∀ {β : Type u} [MetricSpace β] (xs : List β) (x : β),
    ∃ l r, A xs = l ++ r ∧ A (xs ++ [x]) = l ++ x :: r
  perm : ∀ {β : Type u} [MetricSpace β] (xs : List β), (A xs).Perm xs
  only_distances : ∀ {β γ : Type u} [MetricSpace β] [MetricSpace γ] (f : β → γ) (xs : List β),
    (∀ a ∈ xs, ∀ b ∈ xs, dist (f a) (f b) = dist a b) → A (xs.map f) = (A xs).map f

variable {m : ℕ} {A : ∀ {β : Type u} [MetricSpace β], List β → List β}

/-! ### The order of the vertices does not depend on `ρ` -/

/-- The point with the same label in the instance of another permutation `ρ'`. -/
def Point.recast {ρ ρ' : Perm (Fin m)} : Point.{u} m ρ → Point.{u} m ρ'
  | vertex a => vertex a
  | mid i => mid i

/-- The vertices of the instance of `ρ`, relabeled as points of the instance of `ρ'`, are the
vertices of the instance of `ρ'`. -/
theorem recast_vertices (ρ ρ' : Perm (Fin m)) :
    (vertices.{u} ρ).map Point.recast = vertices.{u} ρ' := by
  simp [vertices, Function.comp_def, Point.recast]

theorem asVertex_recast {ρ ρ' : Perm (Fin m)} (x : Point.{u} m ρ) :
    (x.recast : Point.{u} m ρ').asVertex = x.asVertex := by
  cases x <;> rfl

/-- Relabeling the vertices between two instances preserves their distances: distinct vertices
are at distance `1` in every instance. -/
theorem dist_recast {ρ ρ' : Perm (Fin m)} {x y : Point.{u} m ρ} (hx : x ∈ vertices ρ)
    (hy : y ∈ vertices ρ) : dist (x.recast : Point.{u} m ρ') y.recast = dist x y := by
  simp only [vertices, List.mem_map] at hx hy
  obtain ⟨a, -, rfl⟩ := hx
  obtain ⟨b, -, rfl⟩ := hy
  by_cases hab : a = b
  · subst hab
    simp
  · simp [dist_eq, Point.recast, d2_vertex_vertex hab]

/-- **Online.** After the vertices have arrived, the tour of an online algorithm is the same for
every permutation `ρ`, up to the relabeling `Point.recast`: the algorithm only uses distances,
and all distances between the vertices are `1` in every instance. -/
theorem tour_vertices_eq (hA : IsOnlineAlgorithm A) (ρ ρ' : Perm (Fin m)) :
    A (vertices.{u} ρ') = (A (vertices.{u} ρ)).map Point.recast := by
  rw [← recast_vertices ρ ρ']
  exact hA.only_distances _ _ fun x hx y hy => dist_recast hx hy

/-- **Online.** After the vertices have arrived, the tour of an online algorithm visits them in
the same order for every permutation `ρ` (`tour_vertices_eq`). -/
theorem filterMap_vertices (hA : IsOnlineAlgorithm A) (ρ ρ' : Perm (Fin m)) :
    (A (vertices.{u} ρ')).filterMap asVertex = (A (vertices.{u} ρ)).filterMap asVertex := by
  rw [tour_vertices_eq hA ρ ρ', List.filterMap_map]
  congr 1
  funext x
  exact asVertex_recast x

/-- **Order kept.** Inserting midpoints does not change the order in which the tour visits the
vertices, since every arrival inserts the new point at one position. -/
theorem filterMap_vertices_append (hA : IsOnlineAlgorithm A) (ρ : Perm (Fin m))
    (ws : List (Point.{u} m ρ)) (hws : ∀ w ∈ ws, w.asVertex = none) :
    (A (vertices ρ ++ ws)).filterMap asVertex = (A (vertices ρ)).filterMap asVertex := by
  induction ws using List.reverseRecOn with
  | nil => simp
  | append_singleton ws w ih =>
    obtain ⟨l, r, h₁, h₂⟩ := hA.legal (vertices ρ ++ ws) w
    have hw := hws w (by simp)
    rw [← List.append_assoc, h₂, ← ih fun w' hw' => hws w' (by simp [hw']), h₁]
    simp [List.filterMap_append, hw]

/-- The order in which the final tour of the algorithm `A` visits the vertices, which is the same
for every input `input ρ` (`filterMap_input_eq`). -/
noncomputable def vertexOrder (A : ∀ {β : Type u} [MetricSpace β], List β → List β) (m : ℕ) :
    List (Fin m) :=
  (A (vertices.{u} (1 : Perm (Fin m)))).filterMap asVertex

/-- The final tour on `input ρ` visits the vertices in the order `vertexOrder A m`, for every
`ρ`: the vertices arrive first (`filterMap_vertices`), and then only midpoints are inserted
(`filterMap_vertices_append`). -/
theorem filterMap_input_eq (hA : IsOnlineAlgorithm A) (ρ : Perm (Fin m)) :
    (A (input.{u} ρ)).filterMap asVertex = vertexOrder A m := by
  rw [input, filterMap_vertices_append hA ρ _ (by simp [midpoints]), vertexOrder,
    filterMap_vertices hA]

/-- The final tour visits every vertex exactly once. -/
theorem vertexOrder_perm (hA : IsOnlineAlgorithm A) :
    (vertexOrder A m).Perm (List.finRange m) := by
  have h := (hA.perm (vertices.{u} (1 : Perm (Fin m)))).filterMap asVertex
  have e : (vertices.{u} (1 : Perm (Fin m))).filterMap asVertex = List.finRange m := by
    simp [vertices, List.filterMap_map, Function.comp_def]
  rwa [e] at h

/-! ### The bound for deterministic algorithms -/

/-- The tour bound `tour_bound`, summed over all permutations `ρ`, in natural numbers. -/
theorem sum_tour_bound (hA : IsOnlineAlgorithm A) (hm : 1 ≤ m) (s : ℕ) :
    4 * s * m * m.factorial ≤ s * ∑ ρ : Perm (Fin m), tourD2 (A (input.{u} ρ)) +
      2 * m * m.factorial + 2 * s * ∑ ρ : Perm (Fin m), cyclicClosePairs s ρ (vertexOrder A m) := by
  have h := Finset.sum_le_sum fun ρ (_ : ρ ∈ Finset.univ) =>
    (filterMap_input_eq hA ρ ▸ tour_bound s hm (hA.perm (input.{u} ρ)))
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin, smul_eq_mul] at h
  linarith

/-- **Arithmetic.** With `L` the sum of the tour lengths over all `F = m!` permutations and `Y`
the sum of `Y_ρ(π)`, the bounds `4 s m F ≤ 2 s L + 2 m F + 2 s Y` (`sum_tour_bound`) and
`(m - 1) Y ≤ m · 2 s F` (`sum_cyclicClosePairs_le`) give `L ≥ F (2 m - m / s - 2 s m / (m - 1))`.
For `√m ≤ s ≤ √m + 1` and `m ≥ 4`, we have `m / s ≤ √m`, and `2 s m / (m - 1) ≤ 2 √m + 4`
since `2 (√m + 1) m ≤ (2 √m + 4) (m - 1)` is equivalent to `(√m - 2) (√m + 1) ≥ 0`. -/
theorem lower_bound_arith {m s F L Y : ℝ} (hm : 4 ≤ m) (hs₁ : √m ≤ s) (hs₂ : s ≤ √m + 1)
    (hF : 0 ≤ F) (h₁ : 4 * s * m * F ≤ 2 * s * L + 2 * m * F + 2 * s * Y)
    (h₂ : (m - 1) * Y ≤ m * (2 * s * F)) :
    F * (2 * m - 3 * √m - 4) ≤ L := by
  set r := √m with hr_def
  have hr2 : r ^ 2 = m := Real.sq_sqrt (by linarith)
  have hr : 2 ≤ r := by
    rw [hr_def, show (2 : ℝ) = √4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hm
  have hs : 0 < s := by linarith
  -- `m / s ≤ √m`
  have hB : m * F ≤ s * r * F := by
    apply mul_le_mul_of_nonneg_right _ hF
    nlinarith
  -- `2 s m / (m - 1) ≤ 2 √m + 4`
  have hA : 2 * s * m ≤ (2 * r + 4) * (m - 1) := by nlinarith
  have hC : (m - 1) * (s * Y) ≤ (m - 1) * ((2 * r + 4) * s * F) := by
    have := mul_le_mul_of_nonneg_left h₂ hs.le
    have h3 := mul_le_mul_of_nonneg_left hA (mul_nonneg hs.le hF)
    nlinarith
  have hD : s * Y ≤ (2 * r + 4) * s * F := le_of_mul_le_mul_left hC (by linarith)
  have hE : 2 * s * (F * (2 * m - 3 * r - 4)) ≤ 2 * s * L := by nlinarith
  exact le_of_mul_le_mul_left hE (by linarith)

/-- **The bound for deterministic algorithms.** For `m ≥ 4` and every deterministic online
algorithm `A`, the sum, over all `m!` permutations `ρ`, of the lengths of the tours of `A` on the
inputs `input ρ` is at least `m! (2 m - 3 √m - 4)`. -/
theorem sum_listCycleLength_ge (hA : IsOnlineAlgorithm A) (hm : 4 ≤ m) :
    (m.factorial : ℝ) * (2 * m - 3 * √(m : ℝ) - 4) ≤
      ∑ ρ : Perm (Fin m), listCycleLength (A (input.{u} ρ)) := by
  set s := ⌈√(m : ℝ)⌉₊
  have h₁ := sum_tour_bound (m := m) hA (by omega) s
  have hπ := vertexOrder_perm (m := m) hA
  have h₂ := sum_cyclicClosePairs_le s (hπ.nodup_iff.2 (List.nodup_finRange m))
    (by rw [hπ.length_eq, List.length_finRange]; omega)
  rw [hπ.length_eq, List.length_finRange] at h₂
  simp only [listCycleLength_eq]
  rw [← Finset.sum_div]
  apply lower_bound_arith (s := s) (Y := ∑ ρ : Perm (Fin m), cyclicClosePairs s ρ (vertexOrder A m))
  · exact_mod_cast hm
  · exact Nat.le_ceil _
  · exact (Nat.ceil_lt_add_one (Real.sqrt_nonneg _)).le
  · positivity
  · have h := (Nat.cast_le (α := ℝ)).2 h₁
    push_cast at h
    linarith
  · have h := (Nat.cast_le (α := ℝ)).2 h₂
    push_cast [Nat.cast_sub (by omega : 1 ≤ m)] at h
    linarith

/-! ### Randomized algorithms -/

/-- **A lower bound for randomized algorithms** (Theorem `thm:lower`). Let `m ≥ 4`, and let `A` be a
randomized online algorithm: for every outcome `ω` of the probability space `(Ω, μ)`, `A ω` is a
deterministic online algorithm, and the length of its tour on every input is a measurable
function of `ω`. Then there are a metric space, an input `xs` of `2 m` distinct requests in it,
with all distances between them in `{1/2, 1, 3/2, 2}`, and a shortest tour `t` through these
requests, of length `m`, such that the expected length of the tour of `A` on `xs` is at least
`2 - 3 / √m - 4 / m` times the length of `t`.

The metric space is `Point m ρ`, the input `input ρ`, and the tour `cycleTour ρ`, for a
permutation `ρ` found by averaging: for every `ω`, the sum over all `ρ` of the length of the
tour of `A ω` on `input ρ` is at least `m! (2 m - 3 √m - 4)` (`sum_listCycleLength_ge`); these
lengths are measurable and bounded, so the sum over `ρ` of their expectations is at least the
same, and some `ρ` has expected length at least `2 m - 3 √m - 4`. -/
theorem randomized_lower_bound {m : ℕ} (hm : 4 ≤ m)
    {Ω : Type v} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : Ω → ∀ {β : Type u} [MetricSpace β], List β → List β)
    (hA : ∀ ω, IsOnlineAlgorithm (A ω))
    (measurable : ∀ {β : Type u} [MetricSpace β] (xs : List β),
      Measurable fun ω => listCycleLength (A ω xs)) :
    ∃ (β : Type u) (_ : MetricSpace β) (xs t : List β), xs.length = 2 * m ∧ xs.Nodup ∧
      (∀ a ∈ xs, ∀ b ∈ xs, a ≠ b → dist a b ∈ ({1 / 2, 1, 3 / 2, 2} : Set ℝ)) ∧
      t.Perm xs ∧ listCycleLength t = m ∧
      (∀ t' : List β, t'.Perm xs → listCycleLength t ≤ listCycleLength t') ∧
      (2 - 3 / Real.sqrt m - 4 / m) * listCycleLength t ≤
        ∫ ω, listCycleLength (A ω xs) ∂μ := by
  -- The length of the tour of `A ω` on `input ρ` is integrable: it is between `0` and `4 m`.
  have hint (ρ : Perm (Fin m)) : Integrable (fun ω => listCycleLength (A ω (input.{u} ρ))) μ := by
    refine Integrable.of_bound (measurable (input ρ)).aestronglyMeasurable (4 * m)
      (Filter.Eventually.of_forall fun ω => ?_)
    have h₀ : 0 ≤ listCycleLength (A ω (input.{u} ρ)) := by
      rw [listCycleLength_eq]
      positivity
    have h₁ := listCycleLength_le (A ω (input.{u} ρ))
    rw [((hA ω).perm _).length_eq, length_input] at h₁
    rw [Real.norm_eq_abs, abs_of_nonneg h₀]
    push_cast at h₁
    linarith
  -- Averaging over `ω`: the expected lengths sum to at least `m! (2 m - 3 √m - 4)`.
  have hsum : (m.factorial : ℝ) * (2 * m - 3 * √(m : ℝ) - 4) ≤
      ∑ ρ : Perm (Fin m), ∫ ω, listCycleLength (A ω (input.{u} ρ)) ∂μ := by
    rw [← integral_finsetSum _ fun ρ _ => hint ρ]
    calc (m.factorial : ℝ) * (2 * m - 3 * √(m : ℝ) - 4)
        = ∫ _ω, (m.factorial : ℝ) * (2 * m - 3 * √(m : ℝ) - 4) ∂μ := by simp
      _ ≤ ∫ ω, ∑ ρ : Perm (Fin m), listCycleLength (A ω (input.{u} ρ)) ∂μ :=
        integral_mono (integrable_const _) (integrable_finsetSum _ fun ρ _ => hint ρ)
          fun ω => sum_listCycleLength_ge (hA ω) hm
  obtain ⟨ρ, -, hρ⟩ : ∃ ρ ∈ (Finset.univ : Finset (Perm (Fin m))),
      (2 * m - 3 * √(m : ℝ) - 4) ≤ ∫ ω, listCycleLength (A ω (input.{u} ρ)) ∂μ := by
    apply Finset.exists_le_of_sum_le Finset.univ_nonempty
    rwa [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  have hm₁ : 1 ≤ m := by omega
  refine ⟨Point.{u} m ρ, inferInstance, input ρ, cycleTour ρ, length_input, nodup_input,
    fun a _ b _ hab => dist_mem hab, cycleTour_perm, listCycleLength_cycleTour hm₁,
    fun t' ht' => (listCycleLength_cycleTour hm₁).trans_le (le_listCycleLength hm₁ ht'), ?_⟩
  have hm₀ : (0 : ℝ) < m := by positivity
  have hr : 0 < √(m : ℝ) := Real.sqrt_pos.2 hm₀
  have hr2 : √(m : ℝ) * √(m : ℝ) = m := Real.mul_self_sqrt hm₀.le
  have : (2 - 3 / √(m : ℝ) - 4 / m) * (m : ℝ) = 2 * m - 3 * √(m : ℝ) - 4 := by
    field_simp
    nlinarith [hr2]
  rw [listCycleLength_cycleTour hm₁, this]
  exact hρ

/-- **No randomized algorithm is better than `2`-competitive.** For every `C < 2` and every
randomized online algorithm `A` as in `randomized_lower_bound`, there are a metric space, an
input `xs` in it, and a tour `t` through the requests of `xs` such that the expected length of
the tour of `A` on `xs` is larger than `C` times the length of `t`. Indeed, for `m ≥ 4` with
`7 / √m < 2 - C`, we have `3 / √m + 4 / m ≤ 7 / √m`, so `2 - 3 / √m - 4 / m > C`. -/
theorem no_randomized_competitive_below_two {C : ℝ} (hC : C < 2)
    {Ω : Type v} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : Ω → ∀ {β : Type u} [MetricSpace β], List β → List β)
    (hA : ∀ ω, IsOnlineAlgorithm (A ω))
    (measurable : ∀ {β : Type u} [MetricSpace β] (xs : List β),
      Measurable fun ω => listCycleLength (A ω xs)) :
    ∃ (β : Type u) (_ : MetricSpace β) (xs t : List β), t.Perm xs ∧
      C * listCycleLength t < ∫ ω, listCycleLength (A ω xs) ∂μ := by
  have hδ : 0 < 2 - C := by linarith
  -- Choose `m ≥ 4` with `√m > 7 / (2 - C)`.
  set m := ⌈(7 / (2 - C)) ^ 2⌉₊ + 4 with hm_def
  have hm4 : 4 ≤ m := by omega
  have hm₀ : (0 : ℝ) < m := by positivity
  have hr : 0 < √(m : ℝ) := Real.sqrt_pos.2 hm₀
  have hlt : 7 / (2 - C) < √(m : ℝ) := by
    rw [Real.lt_sqrt (by positivity)]
    have := Nat.le_ceil ((7 / (2 - C)) ^ 2)
    have h : ((⌈(7 / (2 - C)) ^ 2⌉₊ + 4 : ℕ) : ℝ) = ⌈(7 / (2 - C)) ^ 2⌉₊ + 4 := by push_cast; rfl
    rw [hm_def, h]
    linarith
  have h7 : 7 / √(m : ℝ) < 2 - C := by
    rw [div_lt_iff₀ hr]
    rwa [div_lt_iff₀ hδ, mul_comm] at hlt
  -- `4 / m ≤ 4 / √m`, since `√m ≤ m`.
  have hsq : √(m : ℝ) ≤ m := by
    rw [Real.sqrt_le_left (by positivity)]
    have : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
    nlinarith
  have h4 : 4 / (m : ℝ) ≤ 4 / √(m : ℝ) := div_le_div_of_nonneg_left (by norm_num) hr hsq
  obtain ⟨β, _, xs, t, -, -, -, ht, hlen, -, hE⟩ := randomized_lower_bound hm4 μ A hA measurable
  refine ⟨β, inferInstance, xs, t, ht, ?_⟩
  rw [hlen] at hE ⊢
  refine lt_of_lt_of_le (mul_lt_mul_of_pos_right ?_ hm₀) hE
  have : 3 / √(m : ℝ) + 4 / √(m : ℝ) = 7 / √(m : ℝ) := by ring
  linarith

/-- **No deterministic algorithm is better than `2`-competitive.** For every `C < 2` and every
deterministic online algorithm `A`, there are a metric space, an input `xs` in it, and a tour `t`
through the requests of `xs` such that the tour of `A` on `xs` is longer than `C` times `t`. This
is the special case of `no_randomized_competitive_below_two` for a probability space with a
single point. -/
theorem no_deterministic_competitive_below_two {C : ℝ} (hC : C < 2)
    (A : ∀ {β : Type u} [MetricSpace β], List β → List β) (hA : IsOnlineAlgorithm A) :
    ∃ (β : Type u) (_ : MetricSpace β) (xs t : List β), t.Perm xs ∧
      C * listCycleLength t < listCycleLength (A xs) := by
  obtain ⟨β, _, xs, t, ht, h⟩ := no_randomized_competitive_below_two hC (Measure.dirac ())
    (fun _ : Unit => A) (fun _ => hA) fun _ => Subsingleton.measurable
  exact ⟨β, inferInstance, xs, t, ht, by simpa [integral_dirac] using h⟩

end DeterministicInsertion.LowerBound
