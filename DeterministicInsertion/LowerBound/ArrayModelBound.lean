module

public import DeterministicInsertion.LowerBound.ArrayModel
public import DeterministicInsertion.Extensions.Pieces

/-!
# The lower bound of `2` in the array model

This file formalizes the remarks after the proof of Theorem `thm:lower` of the paper on the array
model. A *randomized algorithm in the array model* is given, as in `randomized_lower_bound`, by a
probability space `(Ω, μ)` and, for every outcome `ω`, a deterministic array algorithm `A ω`
(`IsArrayAlgorithm`, with any number of cells), such that the cost of `A ω` on every input is a
measurable function of `ω`. The input is fixed in advance, and the horizon is its length.

* **Tour cost** (`randomized_array_lower_bound`). If the cost is the length of the tour that
  returns from the last occupied cell to the first, Theorem `thm:lower` holds with the same bound:
  every array algorithm is an insertion algorithm (`IsArrayAlgorithm.isOnlineAlgorithm`), so the
  bound `sum_listCycleLength_ge` for deterministic algorithms applies to every `A ω`
  (`sum_array_tour_ge`), and averaging over `ω` (`exists_le_integral_of_le_sum`) gives an input
  of `2 m` requests on which the expected cost is at least `2 - 3 / √m - 4 / m` times the
  shortest tour.
* **Path cost** (`randomized_array_path_lower_bound`). If the cost is the length of the path
  through the occupied cells, the ratio still tends to `2`: in the instances of the lower bound,
  this path is shorter than the tour by at most `2` (`listCycleLength_le_linearLength_add_two`),
  so the expected cost is at least `2 m - 3 √m - 6` for some input (`sum_array_path_ge`), while a
  shortest path through the requests has length `m - 1/2 < m` (`linearLength_cycleTour`,
  `le_linearLength`). Hence the ratio is at least `2 - 3 / √m - 6 / m`, which is at least
  `2 - 6 / √m` since `m ≥ 4`.
* **No ratio below `2`** (`no_randomized_array_competitive_below_two`,
  `no_randomized_array_path_competitive_below_two`). For both costs, no randomized array
  algorithm is `C`-competitive for any `C < 2`.

The measurability assumption concerns only the cost that is read off the arrays: the length of
the tour for the tour cost, and the length of the path for the path cost. So the averaging over
`ω` is done directly on these costs, for the inputs `input ρ`
(`exists_le_integral_of_le_sum`). It cannot be delegated to `randomized_lower_bound`, whose
measurability assumption also concerns the tours of the insertion algorithms
`arrayTour (A ω) (2 m)` on inputs longer than the horizon, which are not read off the arrays; and
for the path cost, the bound on the expected path is not deduced from the expected tour, whose
length need not be measurable.
-/

@[expose] public section

open Equiv MeasureTheory

namespace DeterministicInsertion.LowerBound

open Point

universe u v

/-! ### Paths in the instances of the lower bound -/

section Paths

variable {m : ℕ} {ρ : Perm (Fin m)}

/-- **Tour and path.** A tour through points of `Point m ρ` is longer than the path through the
same points in the same order by at most `2`: the difference is the distance from the last point
back to the first one, and all distances are at most `2`. -/
theorem listCycleLength_le_linearLength_add_two (T : List (Point.{u} m ρ)) :
    listCycleLength T ≤ Extension.linearLength T + 2 := by
  cases T with
  | nil => simp [listCycleLength, Extension.linearLength]
  | cons a l =>
    change pathFrom a (l ++ [a]) ≤ pathFrom a l + 2
    rw [Extension.pathFrom_append_last]
    have h₁ : pathFrom (l.getLastD a) [a] = dist (l.getLastD a) a := by simp [pathFrom]
    have h₂ : (d2 (l.getLastD a) a : ℝ) ≤ 4 := by exact_mod_cast d2_le_four _ _
    rw [h₁, dist_eq]
    linarith

/-- **The shortest path.** Every path through the `2 m ≥ 2` points of the input has length at
least `m - 1/2`: its `2 m - 1` steps join distinct points, at distance at least `1/2`. -/
theorem le_linearLength (hm : 1 ≤ m) {T : List (Point.{u} m ρ)} (hT : T.Perm (input ρ)) :
    (m : ℝ) - 1 / 2 ≤ Extension.linearLength T := by
  have hlen : T.length = 2 * m := hT.length_eq.trans length_input
  obtain ⟨a, l, rfl⟩ :=
    List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos (by omega : 0 < T.length))
  have h := length_le_pathD2 (List.Pairwise.isChain (hT.nodup_iff.2 nodup_input))
  have hl : l.length = 2 * m - 1 := by
    simp only [List.length_cons] at hlen
    omega
  change (m : ℝ) - 1 / 2 ≤ pathFrom a l
  rw [pathFrom_eq]
  have h' : ((2 * m - 1 : ℕ) : ℝ) ≤ pathD2 a l := by
    rw [← hl]
    exact_mod_cast h
  rw [Nat.cast_sub (by omega)] at h'
  push_cast at h'
  linarith

/-- **The shortest path.** The tour `cycleTour ρ` along the subdivided cycle, read as a path, has
length `m - 1/2`: it is the tour of length `m` without its closing step, which joins distinct
points and so has length at least `1/2`; and no path through the input is shorter
(`le_linearLength`). -/
theorem linearLength_cycleTour (hm : 1 ≤ m) :
    Extension.linearLength (cycleTour ρ) = (m : ℝ) - 1 / 2 := by
  refine le_antisymm ?_ (le_linearLength hm cycleTour_perm)
  have hlen : (cycleTour ρ).length = 2 * m := cycleTour_perm.length_eq.trans length_input
  have hnd : (cycleTour ρ).Nodup := cycleTour_perm.nodup_iff.2 nodup_input
  have htour : listCycleLength (cycleTour ρ) = m := listCycleLength_cycleTour hm
  obtain ⟨a, l, hal⟩ :=
    List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos (by omega : 0 < (cycleTour ρ).length))
  rw [hal] at hlen hnd htour ⊢
  change pathFrom a (l ++ [a]) = m at htour
  change pathFrom a l ≤ m - 1 / 2
  rw [Extension.pathFrom_append_last] at htour
  -- The closing step, from the last point back to `a`, joins distinct points.
  obtain ⟨l', b, rfl⟩ : ∃ l' b, l = l' ++ [b] := by
    rcases List.eq_nil_or_concat l with h | ⟨l', b, h⟩
    · simp only [h, List.length_cons, List.length_nil] at hlen
      omega
    · exact ⟨l', b, by simpa using h⟩
  have hba : b ≠ a := by
    rintro rfl
    exact (List.nodup_cons.1 hnd).1 (by simp)
  have hstep : (1 : ℝ) ≤ d2 b a := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 fun h => hba (d2_eq_zero.1 h)
  simp only [List.getLastD_concat, pathFrom, dist_eq, add_zero] at htour
  linarith

end Paths

/-! ### Averaging over the random choices -/

/-- **Averaging.** Let `f i` be finitely many integrable random variables on a probability space,
whose sum is at least `N k` at every outcome, where `N` is their number. Then some `f i` has
expectation at least `k`: the sum of the expectations is the expectation of the sum, which is at
least `N k`. -/
theorem exists_le_integral_of_le_sum {ι Ω : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {f : ι → Ω → ℝ} (hf : ∀ i, Integrable (f i) μ)
    {k : ℝ} (hk : ∀ ω, (Fintype.card ι : ℝ) * k ≤ ∑ i, f i ω) : ∃ i, k ≤ ∫ ω, f i ω ∂μ := by
  have hsum : (Fintype.card ι : ℝ) * k ≤ ∑ i, ∫ ω, f i ω ∂μ := by
    rw [← integral_finsetSum _ fun i _ => hf i]
    calc (Fintype.card ι : ℝ) * k = ∫ _ω, (Fintype.card ι : ℝ) * k ∂μ := by simp
      _ ≤ ∫ ω, ∑ i, f i ω ∂μ :=
        integral_mono (integrable_const _) (integrable_finsetSum _ fun i _ => hf i) hk
  obtain ⟨i, -, hi⟩ := Finset.exists_le_of_sum_le (f := fun _ => k)
    (g := fun i => ∫ ω, f i ω ∂μ) Finset.univ_nonempty
    (by rwa [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])
  exact ⟨i, hi⟩

/-- `(2 - 3 / √m - c / m) m = 2 m - 3 √m - c` for `m > 0`. -/
theorem factor_mul_eq {m c : ℝ} (hm : 0 < m) :
    (2 - 3 / √m - c / m) * m = 2 * m - 3 * √m - c := by
  have hr : 0 < √m := Real.sqrt_pos.2 hm
  have hr2 : √m * √m = m := Real.mul_self_sqrt hm.le
  field_simp
  nlinarith [hr2]

/-! ### Deterministic array algorithms -/

section Deterministic

variable {m : ℕ} {A : ∀ {β : Type u} [MetricSpace β], ℕ → List β → List (ℕ × β)}

/-- **The tour cost of deterministic array algorithms.** For `m ≥ 4` and every deterministic
array algorithm `A`, the sum, over all `m!` permutations `ρ`, of the lengths of the tours read off
the array of `A` after the `2 m` requests of `input ρ`, with horizon `2 m`, is at least
`m! (2 m - 3 √m - 4)`. This is `sum_listCycleLength_ge` for the insertion algorithm
`arrayTour A (2 m)` (`IsArrayAlgorithm.isOnlineAlgorithm`), which reads the array from left to
right on these inputs (`arrayTour_of_length_le`). -/
theorem sum_array_tour_ge (hA : IsArrayAlgorithm A) (hm : 4 ≤ m) :
    (m.factorial : ℝ) * (2 * m - 3 * √(m : ℝ) - 4) ≤
      ∑ ρ : Perm (Fin m), listCycleLength ((A (2 * m) (input.{u} ρ)).map Prod.snd) := by
  have h := sum_listCycleLength_ge (hA.isOnlineAlgorithm (n := 2 * m) (by omega)) hm
  have e (ρ : Perm (Fin m)) :
      arrayTour A (2 * m) (input.{u} ρ) = (A (2 * m) (input.{u} ρ)).map Prod.snd :=
    arrayTour_of_length_le length_input.le
  simpa only [e] using h

/-- **The path cost of deterministic array algorithms.** For `m ≥ 4` and every deterministic
array algorithm `A`, the sum, over all `m!` permutations `ρ`, of the lengths of the paths read
off the array of `A` after the `2 m` requests of `input ρ` is at least `m! (2 m - 3 √m - 6)`:
every path is shorter than the corresponding tour by at most `2`
(`listCycleLength_le_linearLength_add_two`, `sum_array_tour_ge`). -/
theorem sum_array_path_ge (hA : IsArrayAlgorithm A) (hm : 4 ≤ m) :
    (m.factorial : ℝ) * (2 * m - 3 * √(m : ℝ) - 6) ≤
      ∑ ρ : Perm (Fin m), Extension.linearLength ((A (2 * m) (input.{u} ρ)).map Prod.snd) := by
  have h₁ := sum_array_tour_ge hA hm
  have h₂ : ∑ ρ : Perm (Fin m), listCycleLength ((A (2 * m) (input.{u} ρ)).map Prod.snd) ≤
      ∑ ρ : Perm (Fin m),
        (Extension.linearLength ((A (2 * m) (input.{u} ρ)).map Prod.snd) + 2) :=
    Finset.sum_le_sum fun ρ _ => listCycleLength_le_linearLength_add_two _
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin, nsmul_eq_mul] at h₂
  linarith

end Deterministic

/-! ### Randomized array algorithms -/

/-- **A lower bound for randomized array algorithms, with the tour cost.** Let `m ≥ 4`, and let
`A` be a randomized algorithm in the array model, with any number of cells: for every outcome `ω`
of the probability space `(Ω, μ)`, `A ω` is a deterministic array algorithm, and the length of the
tour read off its array, which returns from the last occupied cell to the first, is a measurable
function of `ω` for every horizon and input. Then there are a metric space, an input `xs` of
`2 m` distinct requests in it, with all distances between them in `{1/2, 1, 3/2, 2}`, and a
shortest tour `t` through these requests, of length `m`, such that, with the horizon
`xs.length = 2 m`, the expected length of the tour read off the array of `A` after the arrival of
`xs` is at least `2 - 3 / √m - 4 / m` times the length of `t`.

As in `randomized_lower_bound`, the input is `input ρ` in `Point m ρ` for a permutation `ρ` found
by averaging (`exists_le_integral_of_le_sum`) the bound `sum_array_tour_ge`, which holds for every
`ω`. -/
theorem randomized_array_lower_bound {m : ℕ} (hm : 4 ≤ m)
    {Ω : Type v} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : Ω → ∀ {β : Type u} [MetricSpace β], ℕ → List β → List (ℕ × β))
    (hA : ∀ ω, IsArrayAlgorithm (A ω))
    (measurable : ∀ {β : Type u} [MetricSpace β] (n : ℕ) (xs : List β),
      Measurable fun ω => listCycleLength ((A ω n xs).map Prod.snd)) :
    ∃ (β : Type u) (_ : MetricSpace β) (xs t : List β), xs.length = 2 * m ∧ xs.Nodup ∧
      (∀ a ∈ xs, ∀ b ∈ xs, a ≠ b → dist a b ∈ ({1 / 2, 1, 3 / 2, 2} : Set ℝ)) ∧
      t.Perm xs ∧ listCycleLength t = m ∧
      (∀ t' : List β, t'.Perm xs → listCycleLength t ≤ listCycleLength t') ∧
      (2 - 3 / Real.sqrt m - 4 / m) * listCycleLength t ≤
        ∫ ω, listCycleLength ((A ω xs.length xs).map Prod.snd) ∂μ := by
  have hm₁ : 1 ≤ m := by omega
  -- The tour lengths are measurable and between `0` and `4 m`, hence integrable.
  have hint (ρ : Perm (Fin m)) :
      Integrable (fun ω => listCycleLength ((A ω (2 * m) (input.{u} ρ)).map Prod.snd)) μ := by
    refine Integrable.of_bound (measurable (2 * m) (input ρ)).aestronglyMeasurable (4 * m)
      (Filter.Eventually.of_forall fun ω => ?_)
    have h₀ : 0 ≤ listCycleLength ((A ω (2 * m) (input.{u} ρ)).map Prod.snd) := by
      rw [listCycleLength_eq]
      positivity
    have h₁ := listCycleLength_le ((A ω (2 * m) (input.{u} ρ)).map Prod.snd)
    rw [((hA ω).perm _ _ (by omega) length_input.le).length_eq, length_input] at h₁
    rw [Real.norm_eq_abs, abs_of_nonneg h₀]
    push_cast at h₁
    linarith
  obtain ⟨ρ, hρ⟩ := exists_le_integral_of_le_sum μ hint (k := 2 * m - 3 * √(m : ℝ) - 4) fun ω => by
    rw [Fintype.card_perm, Fintype.card_fin]
    exact sum_array_tour_ge (hA ω) hm
  refine ⟨Point.{u} m ρ, inferInstance, input ρ, cycleTour ρ, length_input, nodup_input,
    fun a _ b _ hab => dist_mem hab, cycleTour_perm, listCycleLength_cycleTour hm₁,
    fun t' ht' => (listCycleLength_cycleTour hm₁).trans_le (le_listCycleLength hm₁ ht'), ?_⟩
  rw [length_input, listCycleLength_cycleTour hm₁, factor_mul_eq (by positivity)]
  exact hρ

/-- **A lower bound for randomized array algorithms, with the path cost.** Let `m ≥ 4`, and let
`A` be a randomized algorithm in the array model, with any number of cells, such that the length
of the path read off the array of `A ω`, through the occupied cells from left to right, is a
measurable function of `ω` for every horizon and input. Then there are a metric space, an input
`xs` of `2 m` distinct requests in it, with all distances between them in `{1/2, 1, 3/2, 2}`,
and a shortest path `t` through these requests, of length `m - 1/2`, such that, with the horizon
`xs.length = 2 m`, the expected length of the path read off the array of `A` after the arrival of
`xs` is at least `2 - 3 / √m - 6 / m` times the length of `t`. Since `6 / m ≤ 3 / √m` for
`m ≥ 4`, this factor is at least `2 - 6 / √m`.

The input is found by averaging (`exists_le_integral_of_le_sum`) the bound `sum_array_path_ge`:
its expected cost is at least `2 m - 3 √m - 6 = (2 - 3 / √m - 6 / m) m`, which is at least
`(2 - 3 / √m - 6 / m) (m - 1/2)` if the factor is nonnegative; otherwise the claim is clear. -/
theorem randomized_array_path_lower_bound {m : ℕ} (hm : 4 ≤ m)
    {Ω : Type v} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : Ω → ∀ {β : Type u} [MetricSpace β], ℕ → List β → List (ℕ × β))
    (hA : ∀ ω, IsArrayAlgorithm (A ω))
    (measurable : ∀ {β : Type u} [MetricSpace β] (n : ℕ) (xs : List β),
      Measurable fun ω => Extension.linearLength ((A ω n xs).map Prod.snd)) :
    ∃ (β : Type u) (_ : MetricSpace β) (xs t : List β), xs.length = 2 * m ∧ xs.Nodup ∧
      (∀ a ∈ xs, ∀ b ∈ xs, a ≠ b → dist a b ∈ ({1 / 2, 1, 3 / 2, 2} : Set ℝ)) ∧
      t.Perm xs ∧ Extension.linearLength t = m - 1 / 2 ∧
      (∀ t' : List β, t'.Perm xs → Extension.linearLength t ≤ Extension.linearLength t') ∧
      (2 - 3 / Real.sqrt m - 6 / m) * Extension.linearLength t ≤
        ∫ ω, Extension.linearLength ((A ω xs.length xs).map Prod.snd) ∂μ := by
  have hm₁ : 1 ≤ m := by omega
  -- The path lengths are measurable and between `0` and `4 m`, hence integrable.
  have hint (ρ : Perm (Fin m)) : Integrable
      (fun ω => Extension.linearLength ((A ω (2 * m) (input.{u} ρ)).map Prod.snd)) μ := by
    refine Integrable.of_bound (measurable (2 * m) (input ρ)).aestronglyMeasurable (4 * m)
      (Filter.Eventually.of_forall fun ω => ?_)
    have h₀ := Extension.linearLength_nonneg ((A ω (2 * m) (input.{u} ρ)).map Prod.snd)
    have h₁ := Extension.linearLength_le_cycle ((A ω (2 * m) (input.{u} ρ)).map Prod.snd)
    have h₂ := listCycleLength_le ((A ω (2 * m) (input.{u} ρ)).map Prod.snd)
    rw [((hA ω).perm _ _ (by omega) length_input.le).length_eq, length_input] at h₂
    rw [Real.norm_eq_abs, abs_of_nonneg h₀]
    push_cast at h₂
    linarith
  obtain ⟨ρ, hρ⟩ := exists_le_integral_of_le_sum μ hint (k := 2 * m - 3 * √(m : ℝ) - 6) fun ω => by
    rw [Fintype.card_perm, Fintype.card_fin]
    exact sum_array_path_ge (hA ω) hm
  refine ⟨Point.{u} m ρ, inferInstance, input ρ, cycleTour ρ, length_input, nodup_input,
    fun a _ b _ hab => dist_mem hab, cycleTour_perm, linearLength_cycleTour hm₁,
    fun t' ht' => (linearLength_cycleTour hm₁).trans_le (le_linearLength hm₁ ht'), ?_⟩
  rw [length_input, linearLength_cycleTour hm₁]
  have hm₂ : (1 : ℝ) / 2 < m := by
    have : (4 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  rcases le_or_gt 0 (2 - 3 / √(m : ℝ) - 6 / m) with hpos | hneg
  · -- A nonnegative factor: `f (m - 1/2) ≤ f m = 2 m - 3 √m - 6`.
    calc (2 - 3 / √(m : ℝ) - 6 / m) * (m - 1 / 2) ≤ (2 - 3 / √(m : ℝ) - 6 / m) * m :=
          mul_le_mul_of_nonneg_left (by linarith) hpos
      _ = 2 * m - 3 * √(m : ℝ) - 6 := factor_mul_eq (by positivity)
      _ ≤ _ := hρ
  · -- A negative factor: the left side is negative, and the expected length is nonnegative.
    exact (mul_neg_of_neg_of_pos hneg (by linarith)).le.trans
      (integral_nonneg fun ω => Extension.linearLength_nonneg _)

/-- For every `C < 2` there is `m ≥ 4` with `C < 2 - 3 / √m - 6 / m`: take `m ≥ 4` with
`√m > 9 / (2 - C)`; then `3 / √m + 6 / m ≤ 9 / √m < 2 - C`, since `√m ≤ m`. -/
theorem exists_lt_factor {C : ℝ} (hC : C < 2) :
    ∃ m : ℕ, 4 ≤ m ∧ C < 2 - 3 / √(m : ℝ) - 6 / m := by
  have hδ : 0 < 2 - C := by linarith
  set m := ⌈(9 / (2 - C)) ^ 2⌉₊ + 4 with hm_def
  refine ⟨m, by omega, ?_⟩
  have hm₀ : (0 : ℝ) < m := by positivity
  have hr : 0 < √(m : ℝ) := Real.sqrt_pos.2 hm₀
  have hlt : 9 / (2 - C) < √(m : ℝ) := by
    rw [Real.lt_sqrt (by positivity)]
    have := Nat.le_ceil ((9 / (2 - C)) ^ 2)
    have h : ((⌈(9 / (2 - C)) ^ 2⌉₊ + 4 : ℕ) : ℝ) = ⌈(9 / (2 - C)) ^ 2⌉₊ + 4 := by
      push_cast
      rfl
    rw [hm_def, h]
    linarith
  have h9 : 9 / √(m : ℝ) < 2 - C := by
    rw [div_lt_iff₀ hr]
    rwa [div_lt_iff₀ hδ, mul_comm] at hlt
  have hsq : √(m : ℝ) ≤ m := by
    rw [Real.sqrt_le_left (by positivity)]
    have : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
    nlinarith
  have h6 : 6 / (m : ℝ) ≤ 6 / √(m : ℝ) := div_le_div_of_nonneg_left (by norm_num) hr hsq
  have : 3 / √(m : ℝ) + 6 / √(m : ℝ) = 9 / √(m : ℝ) := by ring
  linarith

/-- **No randomized array algorithm is better than `2`-competitive, with the tour cost.** For
every `C < 2` and every randomized array algorithm `A` as in `randomized_array_lower_bound`, there
are a metric space, an input `xs` in it, and a tour `t` through the requests of `xs` such that,
with the horizon `xs.length`, the expected length of the tour read off the array of `A` is larger
than `C` times the length of `t`. -/
theorem no_randomized_array_competitive_below_two {C : ℝ} (hC : C < 2)
    {Ω : Type v} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : Ω → ∀ {β : Type u} [MetricSpace β], ℕ → List β → List (ℕ × β))
    (hA : ∀ ω, IsArrayAlgorithm (A ω))
    (measurable : ∀ {β : Type u} [MetricSpace β] (n : ℕ) (xs : List β),
      Measurable fun ω => listCycleLength ((A ω n xs).map Prod.snd)) :
    ∃ (β : Type u) (_ : MetricSpace β) (xs t : List β), t.Perm xs ∧
      C * listCycleLength t < ∫ ω, listCycleLength ((A ω xs.length xs).map Prod.snd) ∂μ := by
  obtain ⟨m, hm, hCm⟩ := exists_lt_factor hC
  obtain ⟨β, _, xs, t, -, -, -, ht, hlen, -, hE⟩ :=
    randomized_array_lower_bound hm μ A hA measurable
  refine ⟨β, inferInstance, xs, t, ht, ?_⟩
  have hm₀ : (0 : ℝ) < m := by positivity
  have h46 : 4 / (m : ℝ) ≤ 6 / m := div_le_div_of_nonneg_right (by norm_num) hm₀.le
  rw [hlen] at hE ⊢
  refine lt_of_lt_of_le (mul_lt_mul_of_pos_right ?_ hm₀) hE
  linarith

/-- **No randomized array algorithm is better than `2`-competitive, with the path cost.** For
every `C < 2` and every randomized array algorithm `A` as in `randomized_array_path_lower_bound`,
there are a metric space, an input `xs` in it, and a path `t` through the requests of `xs` such
that, with the horizon `xs.length`, the expected length of the path read off the array of `A` is
larger than `C` times the length of `t`. -/
theorem no_randomized_array_path_competitive_below_two {C : ℝ} (hC : C < 2)
    {Ω : Type v} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : Ω → ∀ {β : Type u} [MetricSpace β], ℕ → List β → List (ℕ × β))
    (hA : ∀ ω, IsArrayAlgorithm (A ω))
    (measurable : ∀ {β : Type u} [MetricSpace β] (n : ℕ) (xs : List β),
      Measurable fun ω => Extension.linearLength ((A ω n xs).map Prod.snd)) :
    ∃ (β : Type u) (_ : MetricSpace β) (xs t : List β), t.Perm xs ∧
      C * Extension.linearLength t <
        ∫ ω, Extension.linearLength ((A ω xs.length xs).map Prod.snd) ∂μ := by
  obtain ⟨m, hm, hCm⟩ := exists_lt_factor hC
  obtain ⟨β, _, xs, t, -, -, -, ht, hlen, -, hE⟩ :=
    randomized_array_path_lower_bound hm μ A hA measurable
  refine ⟨β, inferInstance, xs, t, ht, ?_⟩
  have hpos : (0 : ℝ) < m - 1 / 2 := by
    have : (4 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  rw [hlen] at hE ⊢
  exact lt_of_lt_of_le (mul_lt_mul_of_pos_right hCm hpos) hE

end DeterministicInsertion.LowerBound
