module

public import DeterministicInsertion.Algorithm

/-! A bounded exact rational implementation of the scale-rounding step. -/

@[expose] public section

namespace DeterministicInsertion

theorem dyadic_le_scale (B : ℕ) : (2 : ℝ) ^ B ≤ scale (2 * (B : ℤ)) := by
  rw [scale, zpow_mul, zpow_natCast]
  norm_num
  exact pow_le_pow_left₀ (by norm_num) (by norm_num) _

theorem scale_le_inverse_dyadic (B : ℕ) :
    scale (-(2 * (B : ℤ))) ≤ ((2 : ℝ) ^ B)⁻¹ := by
  change ((3 / 2 : ℝ) ^ (-(2 * (B : ℤ)))) ≤ _
  rw [zpow_neg]
  exact inv_anti₀ (by positivity) (dyadic_le_scale B)

theorem roundUp_bounds {d : ℝ} (hd : 0 < d) {B : ℕ}
    (hlo : ((2 : ℝ) ^ B)⁻¹ ≤ d) (hhi : d ≤ (2 : ℝ) ^ B) :
    -(2 * (B : ℤ)) ≤ roundUp d hd ∧ roundUp d hd ≤ 2 * (B : ℤ) := by
  exact ⟨scale_strictMono.le_iff_le.mp ((scale_le_inverse_dyadic B).trans
      (hlo.trans (roundUp_spec d hd).2)), (roundUp_le_iff d hd _).mpr (hhi.trans (dyadic_le_scale B))⟩

def roundCandidates (B : ℕ) : List ℤ :=
  (List.range (4 * B + 1)).map fun i : ℕ => (i : ℤ) - 2 * B

def roundRational (d : ℚ) (B : ℕ) : Option ℤ :=
  (roundCandidates B).find? fun j => d ≤ (3 / 2 : ℚ) ^ j

theorem roundCandidates_length (B : ℕ) : (roundCandidates B).length = 4 * B + 1 := by
  simp [roundCandidates]

private theorem ratio_scale_cast (d : ℚ) (j : ℤ) :
    (d ≤ (3 / 2 : ℚ) ^ j) ↔ (d : ℝ) ≤ scale j := by
  have he : (((3 / 2 : ℚ) ^ j : ℚ) : ℝ) = scale j := by simp [scale]
  rw [← he]
  exact_mod_cast Iff.rfl

theorem roundRational_eq {d : ℚ} (hd : 0 < (d : ℝ)) {B : ℕ}
    (hlo : ((2 : ℝ) ^ B)⁻¹ ≤ (d : ℝ)) (hhi : (d : ℝ) ≤ (2 : ℝ) ^ B) :
    roundRational d B = some (roundUp (d : ℝ) hd) := by
  let j := roundUp (d : ℝ) hd
  obtain ⟨hl, hh⟩ := roundUp_bounds hd hlo hhi
  have hi₀ : 0 ≤ j + 2 * (B : ℤ) := by change -(2 * (B : ℤ)) ≤ j at hl; omega
  let i := (j + 2 * (B : ℤ)).toNat
  have hi₁ : (i : ℤ) = j + 2 * (B : ℤ) := Int.toNat_of_nonneg hi₀
  have hi : i < (roundCandidates B).length := by
    rw [roundCandidates_length]
    change j ≤ 2 * (B : ℤ) at hh
    omega
  change (roundCandidates B).find? _ = some j
  refine List.find?_eq_some_iff_getElem.mpr ⟨?_, i, hi, ?_, ?_⟩
  · exact decide_eq_true ((ratio_scale_cast d j).mpr (roundUp_spec _ hd).2)
  · simp only [roundCandidates, List.getElem_map, List.getElem_range]
    omega
  · intro l hlil
    have hlt : (l : ℤ) - 2 * (B : ℤ) < j := by omega
    have hnot : ¬ d ≤ (3 / 2 : ℚ) ^ ((l : ℤ) - 2 * (B : ℤ)) := by
      rw [ratio_scale_cast, ← roundUp_le_iff _ hd]
      exact not_le_of_gt hlt
    simpa [roundCandidates] using hnot

theorem binary_ratio_bounds {a b B : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hA : a ≤ 2 ^ B) (hB : b ≤ 2 ^ B) :
    ((2 : ℝ) ^ B)⁻¹ ≤ (a : ℝ) / b ∧ (a : ℝ) / b ≤ (2 : ℝ) ^ B := by
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hA' : (a : ℝ) ≤ (2 : ℝ) ^ B := by exact_mod_cast hA
  have hB' : (b : ℝ) ≤ (2 : ℝ) ^ B := by exact_mod_cast hB
  have hpos : (0 : ℝ) < b := by linarith
  constructor
  · rw [inv_eq_one_div]
    exact (div_le_div_of_nonneg_left (by norm_num) hpos hB').trans
      (div_le_div_of_nonneg_right ha' hpos.le)
  · exact (div_le_self (by linarith) hb').trans hA'

end DeterministicInsertion
