module

public import DeterministicInsertion.Extensions.ArrayCorrect
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The size of the constants of the array theorem

For a parameter `q ≥ 1`, the array allocator uses the grouping `g = 7q` with
`F = scale g = (3/2) ^ (7q)`, the cutoff `arrayCutoff q = (1 + 8 K_root B) ^ q` with
`K_root = rootCopyBound g` and `B = branchCount g`, and it is `arrayRatio q`-competitive, where
`arrayRatio q = max (arrayCutoff q) (9 q K_batch C)` with `K_batch = batchConstant g` and
`C = competitiveConstant`.

* `arrayCutoff_bounds`: `exp ((28/5) q²) ≤ arrayCutoff q ≤ exp (15 q²)` for `q ≥ 1`. More
  precisely, `F² ≤ 1 + 8 K_root B ≤ 2565 F²`, so that `log (arrayCutoff q) = 14 log(3/2) q² + O(q)`
  with `14 log(3/2) ≈ 5.68`.
* `batch_term_le`: `9 q K_batch C ≤ exp (68 + 23 q / 2)`, since `K_batch ≤ 3300 F³`.
* `arrayRatio_dominated`: for `q ≥ 4` the cutoff dominates, `arrayRatio q = arrayCutoff q`.
* `arrayRatio_parameter_bounds`: for `0 < δ ≤ 1` and the parameter `q = arrayParameter δ = ⌈3/δ⌉`
  of `polynomial_array_online_tsp`, `exp (50 / δ²) ≤ arrayRatio q ≤ exp (144 / δ²)`.
-/

@[expose] public section

open Real

namespace DeterministicInsertion.Extension

/-- The parameter of the array theorem for `δ > 0`: the least `q` with `3 / q ≤ δ`. -/
noncomputable def arrayParameter (δ : ℝ) : ℕ := ⌈3 / δ⌉₊

theorem arrayParameter_spec {δ : ℝ} (hδ : 0 < δ) :
    0 < arrayParameter δ ∧ 3 / (arrayParameter δ : ℝ) ≤ δ := by
  have h3 : 0 < 3 / δ := by positivity
  have hq : 3 / δ ≤ (arrayParameter δ : ℝ) := Nat.le_ceil _
  have hpos : (0 : ℝ) < arrayParameter δ := h3.trans_le hq
  refine ⟨by exact_mod_cast hpos, ?_⟩
  rw [div_le_iff₀ hpos]
  rw [div_le_iff₀ hδ] at hq
  linarith

theorem arrayParameter_le {δ : ℝ} (hδ : 0 < δ) : (arrayParameter δ : ℝ) ≤ 3 / δ + 1 :=
  (Nat.ceil_lt_add_one (by positivity)).le

theorem three_halves_le_exp : (3 / 2 : ℝ) ≤ exp (1 / 2) := by
  have h := exp_one_gt_d9
  have he : exp (1 / 2) ^ 2 = exp 1 := by rw [← exp_nat_mul]; norm_num
  nlinarith [exp_pos (1 / 2)]

theorem exp_le_three_halves : exp (2 / 5) ≤ 3 / 2 := by
  have h := exp_one_lt_d9
  have he : exp (2 / 5) ^ 5 = exp 1 ^ 2 := by
    rw [← exp_nat_mul, ← exp_nat_mul]
    norm_num
  by_contra hc
  push Not at hc
  have hp : (3 / 2 : ℝ) ^ 5 < exp (2 / 5) ^ 5 := pow_lt_pow_left₀ hc (by norm_num) (by norm_num)
  rw [he] at hp
  nlinarith [exp_pos 1]

theorem scale_nat (g : ℕ) : scale (g : ℤ) = (3 / 2 : ℝ) ^ g := by rw [scale, zpow_natCast]

theorem scale_nat_le_exp (g : ℕ) : scale (g : ℤ) ≤ exp (g / 2) := by
  rw [scale_nat]
  calc
    (3 / 2 : ℝ) ^ g ≤ exp (1 / 2) ^ g := pow_le_pow_left₀ (by norm_num) three_halves_le_exp g
    _ = exp (g / 2) := by rw [← exp_nat_mul]; ring_nf

theorem exp_le_scale_nat (g : ℕ) : exp (2 * g / 5) ≤ scale (g : ℤ) := by
  rw [scale_nat]
  calc
    exp (2 * g / 5) = exp (2 / 5) ^ g := by rw [← exp_nat_mul]; ring_nf
    _ ≤ (3 / 2 : ℝ) ^ g := pow_le_pow_left₀ (exp_pos _).le exp_le_three_halves g

theorem scale_seven_le {q : ℕ} (hq : 1 ≤ q) : (17 : ℝ) ≤ scale ((7 * q : ℕ) : ℤ) := by
  rw [scale_nat]
  calc
    (17 : ℝ) ≤ (3 / 2) ^ 7 := by norm_num
    _ ≤ (3 / 2) ^ (7 * q) := pow_le_pow_right₀ (by norm_num) (by omega)

theorem branchCount_bounds (g : ℕ) :
    14 * scale g ≤ branchCount g ∧ (branchCount g : ℝ) ≤ 14 * scale g + 2 := by
  have hF := scale_pos (g : ℤ)
  have h₁ := Nat.le_ceil (12 * scale (g : ℤ))
  have h₂ := Nat.le_ceil (2 * scale (g : ℤ))
  have h₃ := Nat.ceil_lt_add_one (show 0 ≤ 12 * scale (g : ℤ) by positivity)
  have h₄ := Nat.ceil_lt_add_one (show 0 ≤ 2 * scale (g : ℤ) by positivity)
  unfold branchCount preferredCount overflowCount
  push_cast
  constructor <;> linarith

theorem rootCopyBound_bounds (g : ℕ) (hF : 6 ≤ scale (g : ℤ)) :
    21 * scale g ≤ rootCopyBound g ∧ (rootCopyBound g : ℝ) ≤ 45 / 2 * scale g + 7 / 2 := by
  set F := scale (g : ℤ)
  have hc₁ := Nat.le_ceil (2 * F)
  have hc₂ := Nat.ceil_lt_add_one (show 0 ≤ 2 * F by positivity)
  have hO : (0 : ℝ) < (overflowCount g : ℝ) := by unfold overflowCount; linarith
  have hx : 3 * overflowConstant g / (2 * overflowCount g) =
      3 * (15 * F ^ 2 + F) / overflowCount g := by
    unfold overflowConstant disorderConstant
    field_simp
    rfl
  have hR₁ := Nat.le_ceil (1 + 3 * overflowConstant g / (2 * overflowCount g))
  have hR₂ := Nat.ceil_lt_add_one (show 0 ≤ 1 + 3 * overflowConstant g / (2 * overflowCount g) by
    unfold overflowConstant disorderConstant
    positivity)
  unfold rootCopyBound
  rw [hx] at hR₁ hR₂ ⊢
  change (2 * F : ℝ) ≤ overflowCount g at hc₁
  change (overflowCount g : ℝ) < 2 * F + 1 at hc₂
  constructor
  · have : 21 * F ≤ 3 * (15 * F ^ 2 + F) / overflowCount g := by
      rw [le_div_iff₀ hO]
      nlinarith
    linarith
  · have : 3 * (15 * F ^ 2 + F) / overflowCount g ≤ 45 / 2 * F + 3 / 2 := by
      rw [div_le_iff₀ hO]
      nlinarith
    linarith

/-- The base `1 + 8 K_root B` of the cutoff. -/
theorem cutoff_base_bounds {q : ℕ} (hq : 1 ≤ q) :
    scale ((7 * q : ℕ) : ℤ) ^ 2 ≤ ((1 + 8 * rootCopyBound (7 * q) * branchCount (7 * q) : ℕ) : ℝ) ∧
      ((1 + 8 * rootCopyBound (7 * q) * branchCount (7 * q) : ℕ) : ℝ) ≤
        2565 * scale ((7 * q : ℕ) : ℤ) ^ 2 := by
  have hF := scale_seven_le hq
  obtain ⟨hU₁, hU₂⟩ := branchCount_bounds (7 * q)
  obtain ⟨hR₁, hR₂⟩ := rootCopyBound_bounds (7 * q) (by linarith)
  set F := scale ((7 * q : ℕ) : ℤ)
  push_cast
  have hU0 : (0 : ℝ) ≤ branchCount (7 * q) := Nat.cast_nonneg _
  have hR0 : (0 : ℝ) ≤ rootCopyBound (7 * q) := Nat.cast_nonneg _
  constructor
  · nlinarith [mul_le_mul hR₁ hU₁ (by positivity) hR0]
  · nlinarith [mul_le_mul hR₂ hU₂ hU0 (by positivity)]

theorem arrayCutoff_le_exp {q : ℕ} (hq : 1 ≤ q) :
    (arrayCutoff q : ℝ) ≤ exp (8 * q + 7 * q ^ 2) := by
  obtain ⟨-, hM⟩ := cutoff_base_bounds hq
  have hF := scale_nat_le_exp (7 * q)
  have h8 : (2565 : ℝ) ≤ exp 8 := by
    have h := exp_one_gt_d9
    have he : exp 8 = exp 1 ^ 8 := by rw [← exp_nat_mul]; norm_num
    rw [he]
    calc
      (2565 : ℝ) ≤ 2.7182818283 ^ 8 := by norm_num
      _ ≤ exp 1 ^ 8 := pow_le_pow_left₀ (by norm_num) h.le 8
  have hM' : ((1 + 8 * rootCopyBound (7 * q) * branchCount (7 * q) : ℕ) : ℝ) ≤ exp (8 + 7 * q) := by
    refine hM.trans ?_
    have hF2 : scale ((7 * q : ℕ) : ℤ) ^ 2 ≤ exp (7 * q) := by
      calc
        _ ≤ exp (((7 * q : ℕ) : ℝ) / 2) ^ 2 :=
          pow_le_pow_left₀ (scale_pos _).le hF 2
        _ = exp (7 * q) := by rw [← exp_nat_mul]; push_cast; ring_nf
    rw [exp_add]
    exact mul_le_mul h8 hF2 (by positivity) (exp_pos _).le
  unfold arrayCutoff
  push_cast
  calc
    _ ≤ exp (8 + 7 * q) ^ q := by
      refine pow_le_pow_left₀ (by positivity) ?_ q
      exact_mod_cast hM'
    _ = _ := by rw [← exp_nat_mul]; ring_nf

theorem exp_le_arrayCutoff {q : ℕ} (hq : 1 ≤ q) : exp (28 / 5 * q ^ 2) ≤ arrayCutoff q := by
  obtain ⟨hM, -⟩ := cutoff_base_bounds hq
  have hF := exp_le_scale_nat (7 * q)
  have hF2 : exp (28 / 5 * q) ≤ scale ((7 * q : ℕ) : ℤ) ^ 2 := by
    calc
      exp (28 / 5 * q) = exp (2 * ((7 * q : ℕ) : ℝ) / 5) ^ 2 := by
        rw [← exp_nat_mul]; push_cast; ring_nf
      _ ≤ _ := pow_le_pow_left₀ (exp_pos _).le hF 2
  unfold arrayCutoff
  push_cast
  calc
    exp (28 / 5 * q ^ 2) = exp (28 / 5 * q) ^ q := by rw [← exp_nat_mul]; ring_nf
    _ ≤ _ := by
      refine pow_le_pow_left₀ (exp_pos _).le (hF2.trans ?_) q
      exact_mod_cast hM

/-- The cutoff is `exp (Θ (q²))`. -/
theorem arrayCutoff_bounds {q : ℕ} (hq : 1 ≤ q) :
    exp (28 / 5 * q ^ 2) ≤ arrayCutoff q ∧ (arrayCutoff q : ℝ) ≤ exp (15 * q ^ 2) := by
  refine ⟨exp_le_arrayCutoff hq, (arrayCutoff_le_exp hq).trans (exp_le_exp.mpr ?_)⟩
  have : (1 : ℝ) ≤ q := by exact_mod_cast hq
  nlinarith

theorem batchConstant_le {g : ℕ} (hF : 17 ≤ scale (g : ℤ)) :
    batchConstant g ≤ 3300 * scale (g : ℤ) ^ 3 := by
  set F := scale (g : ℤ)
  have hP := Nat.ceil_lt_add_one (show 0 ≤ 12 * F by positivity)
  unfold batchConstant overflowConstant disorderConstant preferredCount
  have hP' : ((⌈12 * F⌉₊ : ℕ) : ℝ) + 2 ≤ 12 * F + 3 := by linarith
  have hD : (0 : ℝ) ≤ 15 * F ^ 2 + 2 * (15 * F ^ 2 + F) := by positivity
  nlinarith [mul_le_mul_of_nonneg_right hP' hD]

theorem competitiveConstant_lt : competitiveConstant < 5 * 10 ^ 24 := by
  norm_num [competitiveConstant, sourceConstant, exceptionalConstant, ε]

/-- The second term of `arrayRatio q`, from the batches, is `exp (O(q))`. -/
theorem batch_term_le {q : ℕ} (hq : 1 ≤ q) :
    9 * q * batchConstant (7 * q) * competitiveConstant ≤ exp (68 + 23 / 2 * q) := by
  have hF := scale_seven_le hq
  have hK := batchConstant_le hF
  have hC := competitiveConstant_lt
  have hC0 := competitiveConstant_pos
  have hF3 : scale ((7 * q : ℕ) : ℤ) ^ 3 ≤ exp (21 / 2 * q) := by
    calc
      _ ≤ exp (((7 * q : ℕ) : ℝ) / 2) ^ 3 :=
        pow_le_pow_left₀ (scale_pos _).le (scale_nat_le_exp _) 3
      _ = _ := by rw [← exp_nat_mul]; push_cast; ring_nf
  have hq' : (q : ℝ) ≤ exp q := by linarith [add_one_le_exp (q : ℝ)]
  have h68 : (9 * 3300 * 5 * 10 ^ 24 : ℝ) ≤ exp 68 := by
    have h := exp_one_gt_d9
    have he : exp 68 = (exp 1 ^ 4) ^ 17 := by rw [← pow_mul, ← exp_nat_mul]; norm_num
    have h4 : (54 : ℝ) ≤ exp 1 ^ 4 :=
      (show (54 : ℝ) ≤ 2.7182818283 ^ 4 by norm_num).trans (pow_le_pow_left₀ (by norm_num) h.le 4)
    rw [he]
    calc
      (9 * 3300 * 5 * 10 ^ 24 : ℝ) ≤ 54 ^ 17 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) h4 17
  have hK0 : 0 ≤ batchConstant (7 * q) := by
    unfold batchConstant overflowConstant disorderConstant
    positivity [scale_pos ((7 * q : ℕ) : ℤ)]
  calc
    9 * q * batchConstant (7 * q) * competitiveConstant ≤
        9 * exp q * (3300 * exp (21 / 2 * q)) * (5 * 10 ^ 24) := by
      gcongr
      exact hK.trans (by gcongr)
    _ = (9 * 3300 * 5 * 10 ^ 24) * (exp q * exp (21 / 2 * q)) := by ring
    _ ≤ exp 68 * (exp q * exp (21 / 2 * q)) := by gcongr
    _ = _ := by rw [← exp_add, ← exp_add]; ring_nf

/-- For `q ≥ 4` the cutoff dominates the competitive ratio of the array allocator. -/
theorem arrayRatio_dominated {q : ℕ} (hq : 4 ≤ q) : arrayRatio q = arrayCutoff q := by
  have hq1 : 1 ≤ q := by omega
  have hF := scale_seven_le hq1
  have hK := batchConstant_le hF
  obtain ⟨hM, -⟩ := cutoff_base_bounds hq1
  set F := scale ((7 * q : ℕ) : ℤ)
  have hC := competitiveConstant_lt
  have hC0 := competitiveConstant_pos
  have hK0 : 0 ≤ batchConstant (7 * q) := by
    unfold batchConstant overflowConstant disorderConstant
    positivity [scale_pos ((7 * q : ℕ) : ℤ)]
  -- `arrayCutoff q ≥ (2352 F²) ^ q ≥ (2352 F²) ^ 4 q / 4 ≥ 9 q 3300 F³ C`, since `F ≥ 85000`.
  have hM' : 2352 * F ^ 2 ≤ ((1 + 8 * rootCopyBound (7 * q) * branchCount (7 * q) : ℕ) : ℝ) := by
    obtain ⟨hU₁, -⟩ := branchCount_bounds (7 * q)
    obtain ⟨hR₁, -⟩ := rootCopyBound_bounds (7 * q) (by linarith)
    push_cast
    have hU0 : (0 : ℝ) ≤ branchCount (7 * q) := Nat.cast_nonneg _
    nlinarith [mul_le_mul hR₁ hU₁ (by positivity) (Nat.cast_nonneg _)]
  have hpow : 9 * q * batchConstant (7 * q) * competitiveConstant ≤ (2352 * F ^ 2) ^ q := by
    have hq' : (4 : ℝ) ≤ q := by exact_mod_cast hq
    have h₁ : (2352 * F ^ 2) ^ q = (2352 * F ^ 2) ^ 4 * (2352 * F ^ 2) ^ (q - 4) := by
      rw [← pow_add]; congr 1; omega
    have h₂ : (q : ℝ) ≤ (2352 * F ^ 2) ^ (q - 4) * 4 := by
      have hb : (2 : ℝ) ≤ 2352 * F ^ 2 := by nlinarith
      have hq4 : ((q - 4 : ℕ) : ℝ) + 1 ≤ 2 ^ (q - 4) := by
        have := Nat.lt_two_pow_self (n := q - 4)
        exact_mod_cast this
      have hpow2 : (2 : ℝ) ^ (q - 4) ≤ (2352 * F ^ 2) ^ (q - 4) :=
        pow_le_pow_left₀ (by norm_num) hb _
      have hcast : ((q - 4 : ℕ) : ℝ) = q - 4 := by rw [Nat.cast_sub hq]; norm_num
      nlinarith
    have hF4 : (85000 : ℝ) ≤ F := by
      change (85000 : ℝ) ≤ scale ((7 * q : ℕ) : ℤ)
      rw [scale_nat]
      calc
        (85000 : ℝ) ≤ (3 / 2) ^ 28 := by norm_num
        _ ≤ (3 / 2) ^ (7 * q) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hF5 : (85000 : ℝ) ^ 5 ≤ F ^ 5 := pow_le_pow_left₀ (by norm_num) hF4 5
    have hrest : (0 : ℝ) ≤ (2352 * F ^ 2) ^ (q - 4) := by positivity
    calc
      9 * q * batchConstant (7 * q) * competitiveConstant ≤
          9 * q * (3300 * F ^ 3) * (5 * 10 ^ 24) := by
        gcongr
      _ ≤ 9 * ((2352 * F ^ 2) ^ (q - 4) * 4) * (3300 * F ^ 3) * (5 * 10 ^ 24) := by gcongr
      _ ≤ (2352 * F ^ 2) ^ 4 * (2352 * F ^ 2) ^ (q - 4) := by
        have hF3 : (0 : ℝ) ≤ F ^ 3 := by positivity
        have : 9 * 4 * 3300 * (5 * 10 ^ 24) * F ^ 3 ≤ (2352 * F ^ 2) ^ 4 := by
          have h8 : (2352 * F ^ 2) ^ 4 = 2352 ^ 4 * F ^ 5 * F ^ 3 := by ring
          rw [h8]
          have hc : (9 * 4 * 3300 * (5 * 10 ^ 24) : ℝ) ≤ 2352 ^ 4 * 85000 ^ 5 := by norm_num
          have hc' : (9 * 4 * 3300 * (5 * 10 ^ 24) : ℝ) ≤ 2352 ^ 4 * F ^ 5 :=
            hc.trans (mul_le_mul_of_nonneg_left hF5 (by norm_num))
          exact mul_le_mul_of_nonneg_right hc' hF3
        nlinarith [mul_le_mul_of_nonneg_left this hrest]
      _ = _ := h₁.symm
  unfold arrayRatio
  refine max_eq_left (hpow.trans ?_)
  unfold arrayCutoff
  push_cast
  exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hM') q

/-- For `0 < δ ≤ 1`, the competitive ratio `arrayRatio q` of the array allocator with the
parameter `q = ⌈3 / δ⌉` is `exp (Θ (1 / δ²))`. -/
theorem arrayRatio_parameter_bounds {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    exp (50 / δ ^ 2) ≤ arrayRatio (arrayParameter δ) ∧
      arrayRatio (arrayParameter δ) ≤ exp (144 / δ ^ 2) := by
  set q := arrayParameter δ
  obtain ⟨hq0, hqδ⟩ := arrayParameter_spec hδ
  have hq1 : 1 ≤ q := hq0
  have hqle := arrayParameter_le hδ
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hinv : 1 ≤ 1 / δ := by rw [le_div_iff₀ hδ]; linarith
  have hqd : (q : ℝ) ≤ 4 / δ := by
    have : 3 / δ + 1 ≤ 4 / δ := by
      rw [show (4 : ℝ) / δ = 3 / δ + 1 / δ by ring]
      linarith
    linarith
  have hq3 : 3 / δ ≤ q := by
    have hqpos : (0 : ℝ) < q := by linarith
    rw [div_le_iff₀ hqpos] at hqδ
    rw [div_le_iff₀ hδ]
    linarith
  have hδ2 : 0 < δ ^ 2 := by positivity
  have hinv2 : 1 / δ ≤ 1 / δ ^ 2 := by
    rw [div_le_div_iff₀ hδ hδ2]
    nlinarith
  constructor
  · refine le_trans ?_ ((exp_le_arrayCutoff hq1).trans (le_max_left _ _))
    refine exp_le_exp.mpr ?_
    have h9 : 9 / δ ^ 2 ≤ (q : ℝ) ^ 2 := by
      have : (3 / δ) ^ 2 ≤ (q : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hq3 2
      rw [div_pow] at this
      linarith
    have : 50 / δ ^ 2 ≤ 28 / 5 * (9 / δ ^ 2) := by
      rw [show 28 / 5 * (9 / δ ^ 2) = 252 / 5 / δ ^ 2 by ring]
      exact div_le_div_of_nonneg_right (by norm_num) hδ2.le
    nlinarith
  · unfold arrayRatio
    have hq2 : (q : ℝ) ^ 2 ≤ 16 / δ ^ 2 := by
      have : (q : ℝ) ^ 2 ≤ (4 / δ) ^ 2 := pow_le_pow_left₀ (by positivity) hqd 2
      rw [div_pow] at this
      linarith
    have hq1' : (q : ℝ) ≤ 4 / δ ^ 2 := by
      have : 4 / δ = 4 * (1 / δ) := by ring
      have : 4 / δ ^ 2 = 4 * (1 / δ ^ 2) := by ring
      nlinarith
    have hone : (1 : ℝ) ≤ 1 / δ ^ 2 := hinv.trans hinv2
    refine max_le ((arrayCutoff_le_exp hq1).trans (exp_le_exp.mpr ?_))
      ((batch_term_le hq1).trans (exp_le_exp.mpr ?_))
    · have : 144 / δ ^ 2 = 8 * (4 / δ ^ 2) + 7 * (16 / δ ^ 2) := by ring
      rw [this]
      nlinarith
    · have : 144 / δ ^ 2 = 68 * (1 / δ ^ 2) + 23 / 2 * (4 / δ ^ 2) + 30 * (1 / δ ^ 2) := by ring
      rw [this]
      nlinarith

end DeterministicInsertion.Extension
