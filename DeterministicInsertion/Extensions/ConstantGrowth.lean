module

public import DeterministicInsertion.Extensions.BilateralFlatness
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Growth of the constants as the exponent approaches its threshold

The remark after the proof of Theorem `thm:ds`: the constant
`C(A, p) = 8 · 2^{p/2} Π_a / (1 - 2^{1-p/2})²` of Theorem `thm:ds` (`davidSchulConstant a p`) grows
like `(p - 2)^{-2}` as `p → 2`. Precisely, for `2 < p ≤ 3`,
`64 Π_a / (p - 2)² ≤ C(A, p) ≤ 512 Π_a / (p - 2)²` (`davidSchulConstant_growth`). Likewise, the
constant `8 · 3^q Π_a / (1 - 2^{1-q})²` of Corollary `cor:alpha` (`alphaConstant a q`) grows like
`(q - 1)^{-2}` as `q → 1` (`alphaConstant_growth`).

Both follow from `x/2 ≤ 1 - 2^{-x} ≤ x` for `0 ≤ x ≤ 1/2` (`one_sub_two_rpow_neg_bounds`).
-/

@[expose] public section

namespace DeterministicInsertion.Extension

/-- For `0 ≤ x ≤ 1/2`, `x/2 ≤ 1 - 2^{-x} ≤ x`. With `t = x log 2`, we have `2^{-x} = e^{-t}`;
the upper bound follows from `e^{-t} ≥ 1 - t` and `log 2 < 1`, the lower bound from
`e^t ≥ 1 + t`, which gives `1 - e^{-t} ≥ t / (1 + t)`, together with
`0.69 < log 2 < 0.7`. -/
theorem one_sub_two_rpow_neg_bounds {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1 / 2) :
    x / 2 ≤ 1 - (2 : ℝ) ^ (-x) ∧ 1 - (2 : ℝ) ^ (-x) ≤ x := by
  have hl₁ := Real.log_two_gt_d9
  have hl₂ := Real.log_two_lt_d9
  set t := x * Real.log 2 with ht
  have h2 : (2 : ℝ) ^ (-x) = Real.exp (-t) := by
    rw [Real.rpow_def_of_pos (by norm_num), ht]
    ring_nf
  have ht₀ : 0 ≤ t := mul_nonneg hx (by linarith)
  rw [h2]
  constructor
  · have he := Real.add_one_le_exp t
    have hexp := Real.exp_pos t
    rw [Real.exp_neg]
    have hinv : (Real.exp t)⁻¹ ≤ 1 - x / 2 := by
      rw [inv_le_iff_one_le_mul₀ hexp]
      nlinarith
    linarith
  · have he := Real.add_one_le_exp (-t)
    nlinarith

/-- **The constant of Theorem `thm:ds` grows like `(p - 2)^{-2}`.** For `2 < p ≤ 3` and every
`a ≥ 0`, `64 Π_a / (p - 2)² ≤ davidSchulConstant a p ≤ 512 Π_a / (p - 2)²`, where
`Π_a = chartConstant a`. Indeed, with `x = (p - 2)/2 ∈ (0, 1/2]`, the denominator
`(1 - 2^{1-p/2})² = (1 - 2^{-x})²` lies between `x²/4` and `x²`, and `2 ≤ 2^{p/2} ≤ 4`. -/
theorem davidSchulConstant_growth (a : ℕ) {p : ℝ} (hp : 2 < p) (hp₃ : p ≤ 3) :
    64 * chartConstant a / (p - 2) ^ 2 ≤ davidSchulConstant a p ∧
      davidSchulConstant a p ≤ 512 * chartConstant a / (p - 2) ^ 2 := by
  have hC := chartConstant_pos a
  unfold davidSchulConstant
  obtain ⟨hlo, hhi⟩ := one_sub_two_rpow_neg_bounds (x := p / 2 - 1) (by linarith) (by linarith)
  rw [show -(p / 2 - 1) = 1 - p / 2 by ring] at hlo hhi
  set r := (2 : ℝ) ^ (1 - p / 2)
  have hd : 0 < p - 2 := by linarith
  have hr : 0 < 1 - r := by linarith
  have hpow₁ : (2 : ℝ) ≤ (2 : ℝ) ^ (p / 2) := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (show (1 : ℝ) ≤ p / 2 by linarith)
  have hpow₂ : (2 : ℝ) ^ (p / 2) ≤ 4 := by
    have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (show p / 2 ≤ (2 : ℕ) by push_cast; linarith)
    rw [Real.rpow_natCast] at h
    linarith
  have hsq₁ : (p - 2) ^ 2 / 16 ≤ (1 - r) ^ 2 := by nlinarith
  have hsq₂ : (1 - r) ^ 2 ≤ (p - 2) ^ 2 / 4 := by nlinarith
  have hCd : 0 ≤ chartConstant a * (p - 2) ^ 2 := by positivity
  constructor
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hsq₂ hC.le, mul_le_mul_of_nonneg_right hpow₁ hCd]
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hsq₁ hC.le, mul_le_mul_of_nonneg_right hpow₂ hCd]

/-- **The constant of Corollary `cor:alpha` grows like `(q - 1)^{-2}`.** For `1 < q ≤ 3/2` and
every `a ≥ 0`, `24 Π_a / (q - 1)² ≤ alphaConstant a q ≤ 288 Π_a / (q - 1)²`. Indeed, with
`x = q - 1 ∈ (0, 1/2]`, `(1 - 2^{1-q})² = (1 - 2^{-x})²` lies between `x²/4` and `x²`, and
`3 ≤ 3^q ≤ 9`. -/
theorem alphaConstant_growth (a : ℕ) {q : ℝ} (hq : 1 < q) (hq₃ : q ≤ 3 / 2) :
    24 * chartConstant a / (q - 1) ^ 2 ≤ alphaConstant a q ∧
      alphaConstant a q ≤ 288 * chartConstant a / (q - 1) ^ 2 := by
  have hC := chartConstant_pos a
  unfold alphaConstant
  obtain ⟨hlo, hhi⟩ := one_sub_two_rpow_neg_bounds (x := q - 1) (by linarith) (by linarith)
  rw [show -(q - 1) = 1 - q by ring] at hlo hhi
  set r := (2 : ℝ) ^ (1 - q)
  have hd : 0 < q - 1 := by linarith
  have hr : 0 < 1 - r := by linarith
  have hpow₁ : (3 : ℝ) ≤ (3 : ℝ) ^ q := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3) hq.le
  have hpow₂ : (3 : ℝ) ^ q ≤ 9 := by
    have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3)
      (show q ≤ (2 : ℕ) by push_cast; linarith)
    rw [Real.rpow_natCast] at h
    linarith
  have hsq₁ : (q - 1) ^ 2 / 4 ≤ (1 - r) ^ 2 := by nlinarith
  have hsq₂ : (1 - r) ^ 2 ≤ (q - 1) ^ 2 := by nlinarith
  have hCd : 0 ≤ chartConstant a * (q - 1) ^ 2 := by positivity
  constructor
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hsq₂ hC.le, mul_le_mul_of_nonneg_right hpow₁ hCd]
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hsq₁ hC.le, mul_le_mul_of_nonneg_right hpow₂ hCd]

end DeterministicInsertion.Extension
