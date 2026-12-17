module

public import DeterministicInsertion.LowerBound.ArraySpace.Epoch
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Randomized algorithms in the array model need more than `n ^ (1 + 1 / (32 c + 3))` cells

This file proves `DeterministicInsertion.LowerBound.randomized_array_space_lower_bound_prefix`: for
every `c ≥ 1` and every large enough horizon `n`, no randomized online algorithm for online metric
TSP in the array model, on the real line, whose cells are below `n ^ (1 + 1 / (32 c + 3))`, is
`c`-competitive in expectation, even against an adversary that fixes the input in advance, and
even on inputs of at most `n - 2` distinct requests in `(0, 1)`. The file `ArraySpace/Padding.lean`
deduces the final form of the theorem, with inputs of exactly `n` distinct requests in `[0, 1]`.

* `not_competitive` is the core of the proof, for parameters `k`, `b`, `h` with `16 c < k`,
  `32 c ≤ b`, `4 h ≤ b`, `2 (b ^ k + 3) ≤ n` and `16 M < h n`, where `M` bounds the cells. If the
  algorithm were `c`-competitive in expectation on the inputs of at most `n - 2` distinct requests
  in `(0, 1)`, then every epoch of the input `epochInput` would end, and would add, in
  expectation, at least `1 / 8` large gap per request (`expect_epoch_step`). Epochs are added
  while fewer than `n / 2` requests have arrived; each epoch has at least one and at most
  `b ^ k + 1` requests, so the inputs used stay below `n - 2` requests, and there are at most
  `n / 2` epochs, whose scales are therefore less than `1`.
  After the last epoch, the expected number of large gaps is at least `n / 16`, while every
  large gap occupies more than `h` cells, so `h n / 16 ≤ M` (`mul_gapSum_largeInd_le`), a
  contradiction.
* `params_spec` shows that `k = ⌊16 c⌋₊ + 1`, `b = ⌊n ^ (1 / (2 k))⌋₊` and `h = ⌊b / 4⌋₊` satisfy
  these conditions for `M = n ^ (1 + 1 / (32 c + 3))` and all large `n`: indeed
  `b ^ k ≤ √n`, and `h ≈ n ^ (1 / (2 k)) / 4`, where `1 / (2 k) > 1 / (32 c + 3)`.
-/

@[expose] public section

open MeasureTheory Filter

namespace DeterministicInsertion.LowerBound

namespace ArraySpace

/-! ### The core of the proof -/

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {A : Ω → List ℝ → List (ℕ × ℝ)} {n k b h : ℕ} {M c : ℝ}

/-- **The epochs.** Suppose that the randomized algorithm is `c`-competitive in expectation on the
inputs of at most `n - 2` distinct requests in `(0, 1)`. As long as all the earlier inputs
`epochInput μ A n k b h i'`, `i' < i`, have fewer than `n / 2` requests, the input
`epochInput μ A n k b h i` of the first `i` epochs has at most `n` requests, and the expected
number of large gaps of the array after it is at least `1 / 8` of its number of requests. In the
induction step, the epoch `i + 1` starts after fewer than `n / 2` requests, hence after at most
`n / 2` epochs (`le_length_epochInput`), so its scale `epochScale n (i + 1)` is less than `1`; the
earlier requests are distinct (`nodup_epochInput`) and lie in `(0, epochScale n i]`
(`epochInput_bounds`); and since `2 (b ^ k + 3) ≤ n`, the inputs during the epoch have at most
`n - 2` requests (`EpochStart`). Then `expect_epoch_step` applies. -/
theorem epochInput_spec (hA : IsRandomArrayAlg n M A) (hcomp : Competitive μ A n c)
    (hc : 0 ≤ c) (hb : 32 * c ≤ b) (hb₀ : 0 < b) (hh : 4 * h ≤ b) (hk : 16 * c < k)
    (hn : 2 * (b ^ k + 3) ≤ n) :
    ∀ i, (∀ i' < i, 2 * (epochInput μ A n k b h i').length < n) →
      (epochInput μ A n k b h i).length ≤ n ∧
        ((epochInput μ A n k b h i).length : ℝ) / 8 ≤
          expect μ A (epochInput μ A n k b h i) (gapSum (largeInd h)) := by
  intro i
  induction i with
  | zero =>
    intro _
    refine ⟨by simp [epochInput], ?_⟩
    simp only [epochInput, List.length_nil, Nat.cast_zero, zero_div]
    exact const_le_expect hA (by simp) fun ω =>
      gapSum_nonneg (List.pairwise_of_forall fun x y => largeInd_nonneg h x y).isChain
  | succ i ih =>
    intro hlt
    obtain ⟨-, hexp⟩ := ih fun i' hi' => hlt i' (by omega)
    have hi := hlt i (by omega)
    set P := epochInput μ A n k b h i
    set D : ℝ := epochScale n (i + 1)
    have hk₁ : 1 ≤ k := by
      have : (0 : ℝ) < k := by linarith
      exact_mod_cast this
    have hiP : i ≤ P.length := le_length_epochInput hb₀ hk₁ i
    have he : EpochStart n k b P D :=
      { pos := epochScale_pos n (i + 1)
        lt_one := epochScale_lt_one (by omega)
        b_pos := hb₀
        nodup := nodup_epochInput hb₀ i
        bounds := fun x hx => by
          obtain ⟨h₀, h₁⟩ := epochInput_bounds hb₀ i x hx
          refine ⟨h₀, ?_⟩
          have : D / 4 = epochScale n i := by simp only [D, epochScale_succ]; ring
          rw [this]
          exact h₁
        length_le := by omega }
    obtain ⟨hJ₁, hJk, hstep⟩ := expect_epoch_step hA hcomp hc hb hh hk he
    set J := endStage μ A k b h P D
    have hlen : (epochInput μ A n k b h (i + 1)).length = P.length + (b ^ J + 1) := by
      rw [epochInput_succ, List.length_append]
      obtain ⟨J', hJ'⟩ : ∃ J', J = J' + 1 := ⟨J - 1, by omega⟩
      change P.length + (stagePoints b D J).length = _
      rw [hJ', length_stagePoints_succ hb₀ he.pos]
    have hbJ : b ^ J ≤ b ^ k := Nat.pow_le_pow_right hb₀ hJk
    refine ⟨by rw [hlen]; omega, ?_⟩
    rw [hlen]
    change ((P.length + (b ^ J + 1) : ℕ) : ℝ) / 8 ≤
      expect μ A (P ++ stagePoints b D J) (gapSum (largeInd h))
    push_cast
    linarith

/-- **The core of the lower bound.** Let `16 c < k`, `32 c ≤ b`, `4 h ≤ b`, `2 (b ^ k + 3) ≤ n`
and `16 M < h n`. Then no randomized online algorithm in the array model with horizon `n` and
cells below `M` is `c`-competitive in expectation on the inputs of at most `n - 2` distinct
requests in `(0, 1)`. Indeed, otherwise let `i` be the first number of epochs after which the input
`epochInput μ A n k b h i` has at least `n / 2` requests (`i ≤ n` by `le_length_epochInput`). By
`epochInput_spec`, it has at most `n` requests, and the expected number of large gaps after it is
at least `n / 16`. Since `h` times the number of large gaps is at most `M`
(`mul_gapSum_largeInd_le`), we get `h n / 16 ≤ M`, a contradiction. -/
theorem not_competitive (hc : 0 < c) (hk : 16 * c < k) (hb : 32 * c ≤ b) (hh : 4 * h ≤ b)
    (hn : 2 * (b ^ k + 3) ≤ n) (hM₀ : 0 ≤ M) (hM : 16 * M < h * n)
    (hA : IsRandomArrayAlg n M A) : ¬ Competitive μ A n c := by
  intro hcomp
  have hb₀ : 0 < b := by
    have : (0 : ℝ) < b := by linarith
    exact_mod_cast this
  have hk₁ : 1 ≤ k := by
    have : (0 : ℝ) < k := by linarith
    exact_mod_cast this
  have hex : ∃ i, n ≤ 2 * (epochInput μ A n k b h i).length :=
    ⟨n, by have := le_length_epochInput (μ := μ) (A := A) (n := n) (h := h) hb₀ hk₁ n; omega⟩
  classical
  have hmin : ∀ i' < Nat.find hex, 2 * (epochInput μ A n k b h i').length < n :=
    fun i' hi' => by
      have := Nat.find_min hex hi'
      omega
  obtain ⟨hlen, hexp⟩ :=
    epochInput_spec hA hcomp hc.le hb hb₀ hh hk hn (Nat.find hex) hmin
  have hge := Nat.find_spec hex
  set X := epochInput μ A n k b h (Nat.find hex)
  have hbound : expect μ A X (fun L => (h : ℝ) * gapSum (largeInd h) L) ≤ M :=
    expect_le_const hA hlen fun ω =>
      mul_gapSum_largeInd_le h hM₀ (hA.fits ω X hlen).1 (hA.fits ω X hlen).2.1
  rw [expect_const_mul] at hbound
  have h₁ : (n : ℝ) ≤ 2 * X.length := by exact_mod_cast hge
  have h₂ : (h : ℝ) * (X.length / 8) ≤ h * expect μ A X (gapSum (largeInd h)) :=
    mul_le_mul_of_nonneg_left hexp (Nat.cast_nonneg _)
  have h₃ : (h : ℝ) * n ≤ h * (2 * X.length) := mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg _)
  linarith

/-! ### The parameters -/

/-- The number of stages `k = ⌊16 c⌋₊ + 1 > 16 c` of an epoch. -/
noncomputable def paramK (c : ℝ) : ℕ := ⌊16 * c⌋₊ + 1

/-- The branching factor `b = ⌊n ^ (1 / (2 k))⌋₊` of the grids, so that `b ^ k ≤ √n`. -/
noncomputable def paramB (c : ℝ) (n : ℕ) : ℕ := ⌊(n : ℝ) ^ ((1 : ℝ) / (2 * paramK c))⌋₊

/-- The threshold `h = ⌊b / 4⌋₊` between small and large gaps. -/
noncomputable def paramH (c : ℝ) (n : ℕ) : ℕ := paramB c n / 4

/-- **The arithmetic.** For `c ≥ 1` and all large `n`, the parameters `k = paramK c`,
`b = paramB c n` and `h = paramH c n` satisfy the conditions of `not_competitive` for
`M = n ^ (1 + 1 / (32 c + 3))`. Here `b ^ k ≤ √n` (so `2 (b ^ k + 3) ≤ n` once `√n ≥ 4`), and
`h ≥ (n ^ (1 / (2 k)) - 4) / 4`, where `1 / (2 k) > 1 / (32 c + 3)` since `2 k ≤ 32 c + 2`. -/
theorem params_spec {c : ℝ} (hc : 1 ≤ c) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀,
      16 * c < paramK c ∧ 32 * c ≤ paramB c n ∧ 4 * paramH c n ≤ paramB c n ∧
        2 * (paramB c n ^ paramK c + 3) ≤ n ∧
        16 * (n : ℝ) ^ (1 + 1 / (32 * c + 3)) < paramH c n * n := by
  set k := paramK c with hkdef
  have hk : 16 * c < k := by
    simp only [hkdef, paramK]
    push_cast
    exact Nat.lt_floor_add_one _
  have hk' : (k : ℝ) ≤ 16 * c + 1 := by
    simp only [hkdef, paramK]
    push_cast
    linarith [Nat.floor_le (show 0 ≤ 16 * c by linarith)]
  have hkpos : (0 : ℝ) < k := by linarith
  set β : ℝ := 1 / (2 * k) with hβdef
  set α : ℝ := 1 / (32 * c + 3) with hαdef
  have hα : 0 < α := by positivity
  have hαβ : α < β := by
    rw [hαdef, hβdef, div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hβ : 0 < β := lt_trans hα hαβ
  have tβ : Tendsto (fun n : ℕ => (n : ℝ) ^ β) atTop atTop :=
    (tendsto_rpow_atTop hβ).comp tendsto_natCast_atTop_atTop
  have tγ : Tendsto (fun n : ℕ => (n : ℝ) ^ (β - α)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 ((tβ.eventually_ge_atTop (32 * c + 1)).and
    ((tγ.eventually_ge_atTop 128).and (eventually_ge_atTop 16)))
  refine ⟨n₀, fun n hn => ?_⟩
  obtain ⟨h₁, h₂, h₃⟩ := hn₀ n hn
  have hn16 : (16 : ℝ) ≤ n := by exact_mod_cast h₃
  have hnpos : (0 : ℝ) < n := by linarith
  set x : ℝ := (n : ℝ) ^ β with hxdef
  have hx₀ : 0 ≤ x := by positivity
  have hb : (paramB c n : ℝ) ≤ x := Nat.floor_le hx₀
  have hb' : x < paramB c n + 1 := Nat.lt_floor_add_one x
  have hbα : 128 * (n : ℝ) ^ α ≤ x := by
    have e : x = (n : ℝ) ^ α * (n : ℝ) ^ (β - α) := by
      rw [hxdef, ← Real.rpow_add hnpos]
      ring_nf
    have : (1 : ℝ) ≤ (n : ℝ) ^ α := Real.one_le_rpow (by linarith) hα.le
    rw [e]
    nlinarith
  refine ⟨hk, by linarith, Nat.mul_div_le _ _, ?_, ?_⟩
  · -- `b ^ k ≤ √n` and `2 (√n + 3) ≤ n`
    have hbk : (paramB c n : ℝ) ^ k ≤ Real.sqrt n := by
      calc (paramB c n : ℝ) ^ k ≤ x ^ k := pow_le_pow_left₀ (Nat.cast_nonneg _) hb k
        _ = Real.sqrt n := by
          rw [hxdef, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _), Real.sqrt_eq_rpow,
            hβdef]
          congr 1
          field_simp
    have hs := Real.mul_self_sqrt (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
    have hs₀ := Real.sqrt_nonneg (n : ℝ)
    have hs₄ : 4 ≤ Real.sqrt n := by nlinarith
    have : (2 * ((paramB c n : ℝ) ^ k + 3)) ≤ n := by nlinarith
    exact_mod_cast this
  · -- `16 n ^ (1 + α) < h n`
    have hh : (paramB c n : ℝ) ≤ 4 * paramH c n + 3 := by
      have : paramB c n ≤ 4 * paramH c n + 3 := by
        simp only [paramH]
        omega
      exact_mod_cast this
    have e : (n : ℝ) ^ (1 + α) = n * (n : ℝ) ^ α := by
      rw [Real.rpow_add hnpos, Real.rpow_one]
    have : (1 : ℝ) ≤ (n : ℝ) ^ α := Real.one_le_rpow (by linarith) hα.le
    have hlt : 16 * (n : ℝ) ^ α < paramH c n := by linarith
    rw [e]
    nlinarith

end ArraySpace

open ArraySpace

universe v

/-- **Randomized algorithms in the array model need more than `n ^ (1 + 1 / (32 c + 3))` cells,
on a prefix of the horizon.** Let `c ≥ 1`. For every large enough horizon `n`, every randomized
online algorithm for online metric TSP in the array model on the real line that uses only the
cells below `n ^ (1 + 1 / (32 c + 3))` fails to be `c`-competitive in expectation: there are an
input `xs` of at most `n - 2` distinct requests, all in the open interval `(0, 1)`, and an ordering
`t` of its requests such that the expected length of the path read from the array after `xs`
exceeds `c` times the length of `t`. (So two more requests, for instance `0` and `1`, can still
arrive after `xs` within the horizon `n`.) The final form of the theorem,
`randomized_array_space_lower_bound`, pads `xs` to exactly `n` distinct requests in `[0, 1]`.

The randomized algorithm is a probability space `(Ω, μ)` and, for every outcome `ω`, a
deterministic online algorithm `A ω` in the array model: one irrevocable write into an empty cell
per arrival, contents listed in increasing order of cells, every cell below
`n ^ (1 + 1 / (32 c + 3))`, every request held once. The contents of the array are a discrete
random variable: the sets `{ω | A ω xs = L}` are measurable. The input `xs` is fixed in advance:
it depends on the law of the algorithm but not on the outcome `ω`.

Proof: for `n ≥ n₀`, the parameters `k = paramK c`, `b = paramB c n` and `h = paramH c n`
satisfy the conditions of `ArraySpace.not_competitive` with `M = n ^ (1 + 1 / (32 c + 3))`
(`ArraySpace.params_spec`), so the algorithm is not `c`-competitive in expectation on the inputs
of at most `n - 2` distinct requests in `(0, 1)`. The proof uses the competitive bound only for
the inputs `epochInput μ A n k b h i ++ stagePoints b (epochScale n (i + 1)) j` (the input after
the stage `j` of the epoch `i + 1`) and the orderings `t` of their requests in increasing order
(`ArraySpace.expect_cost_le`), so one of these is a witness. -/
theorem randomized_array_space_lower_bound_prefix {c : ℝ} (hc : 1 ≤ c) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀,
      ∀ {Ω : Type v} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
        [MeasureTheory.IsProbabilityMeasure μ] (A : Ω → List ℝ → List (ℕ × ℝ)),
        (∀ (ω : Ω) (xs : List ℝ) (x : ℝ), xs.length < n →
          ∃ k : ℕ, k ∉ (A ω xs).map Prod.fst ∧ (A ω (xs ++ [x])).Perm ((k, x) :: A ω xs)) →
        (∀ (ω : Ω) (xs : List ℝ), xs.length ≤ n →
          (A ω xs).Pairwise (fun a b => a.1 < b.1) ∧
          (∀ a ∈ A ω xs, (a.1 : ℝ) < (n : ℝ) ^ (1 + 1 / (32 * c + 3))) ∧
          ((A ω xs).map Prod.snd).Perm xs) →
        (∀ (xs : List ℝ) (L : List (ℕ × ℝ)), MeasurableSet {ω | A ω xs = L}) →
        ∃ xs t : List ℝ, xs.length + 2 ≤ n ∧ xs.Nodup ∧ (∀ x ∈ xs, 0 < x ∧ x < 1) ∧
          t.Perm xs ∧
          c * spaceLinearLength t < ∫ ω, spaceLinearLength ((A ω xs).map Prod.snd) ∂μ := by
  obtain ⟨n₀, hn₀⟩ := params_spec hc
  refine ⟨n₀, fun n hn Ω _ μ _ A hW hF hmeas => ?_⟩
  obtain ⟨hk, hb, hh, hn', hM⟩ := hn₀ n hn
  have hA : IsRandomArrayAlg n ((n : ℝ) ^ (1 + 1 / (32 * c + 3))) A :=
    ⟨fun ω => hW ω, fun ω => hF ω, hmeas⟩
  have hnot := not_competitive (μ := μ) (by linarith) hk hb hh hn' (by positivity) hM hA
  unfold Competitive at hnot
  push Not at hnot
  exact hnot

end DeterministicInsertion.LowerBound
