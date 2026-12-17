module

public import DeterministicInsertion.Extensions.ArrayCorrect
public import DeterministicInsertion.AdaptiveBinary
public import Mathlib.Data.Rat.Floor
public import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas

/-! Exact arithmetic for the horizon, batch dimensions, and guide bands. -/

@[expose] public section

namespace DeterministicInsertion.Extension

def ratScale (j : ℤ) : ℚ := (binaryScale j).value

@[simp] theorem ratScale_cast (j : ℤ) : (ratScale j : ℝ) = scale j := by
  simp [ratScale, scale]

/-- The ceiling of a quotient of natural numbers is an integer division. -/
theorem ceil_natCast_div {a b : ℕ} (hb : 0 < b) : ⌈(a : ℝ) / b⌉₊ = (a + b - 1) / b := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  apply le_antisymm
  · apply Nat.ceil_le.mpr
    rw [div_le_iff₀ hb']
    have h := Nat.div_add_mod (a + b - 1) b
    have hm := Nat.mod_lt (a + b - 1) hb
    have : a ≤ (a + b - 1) / b * b := by
      have := Nat.mul_comm b ((a + b - 1) / b)
      omega
    exact_mod_cast this
  · have hc := Nat.le_ceil ((a : ℝ) / b)
    rw [div_le_iff₀ hb'] at hc
    have hc' : a ≤ ⌈(a : ℝ) / b⌉₊ * b := by exact_mod_cast hc
    apply (Nat.div_le_iff_le_mul_add_pred hb).mpr
    have := Nat.mul_comm b ⌈(a : ℝ) / b⌉₊
    omega

/-! The constants of the grouped tree are computed with integers: `F = 3 ^ g / 2 ^ g`, and a
ceiling `⌈a / b⌉` of a quotient of natural numbers is the integer division `(a + b - 1) / b`. -/

/-- `⌈12 F⌉ = ⌈12 * 3 ^ g / 2 ^ g⌉`, the number of preferred slots. -/
def binaryPreferred (g : ℕ) : ℕ :=
  let D := 2 ^ g
  (12 * 3 ^ g + D - 1) / D

/-- `⌈2 F⌉ = ⌈2 * 3 ^ g / 2 ^ g⌉`, the number of overflow slots. -/
def binaryOverflow (g : ℕ) : ℕ :=
  let D := 2 ^ g
  (2 * 3 ^ g + D - 1) / D

def binaryRadix (g : ℕ) : ℕ := binaryPreferred g + binaryOverflow g

/-- The bound `⌈1 + 3 K_ovf / (2 ⌈2F⌉)⌉` on the copies of the root, where
`K_ovf = 2 (15 F ^ 2 + F)`: since `15 F ^ 2 + F = (15 * 9 ^ g + 6 ^ g) / 4 ^ g`, it is
`1 + ⌈3 (15 * 9 ^ g + 6 ^ g) / (4 ^ g ⌈2F⌉)⌉`. -/
def binaryRootCopies (g : ℕ) : ℕ :=
  let Y := 4 ^ g * binaryOverflow g
  1 + (3 * (15 * 9 ^ g + 6 ^ g) + Y - 1) / Y

@[simp] theorem binaryPreferred_eq (g : ℕ) : binaryPreferred g = preferredCount g := by
  rw [binaryPreferred, preferredCount, scale, zpow_natCast, div_pow,
    show (12 : ℝ) * ((3 : ℝ) ^ g / 2 ^ g) = ((12 * 3 ^ g : ℕ) : ℝ) / ((2 ^ g : ℕ) : ℝ) by
      push_cast; ring, ceil_natCast_div (by positivity)]

@[simp] theorem binaryOverflow_eq (g : ℕ) : binaryOverflow g = overflowCount g := by
  rw [binaryOverflow, overflowCount, scale, zpow_natCast, div_pow,
    show (2 : ℝ) * ((3 : ℝ) ^ g / 2 ^ g) = ((2 * 3 ^ g : ℕ) : ℝ) / ((2 ^ g : ℕ) : ℝ) by
      push_cast; ring, ceil_natCast_div (by positivity)]

theorem binaryOverflow_pos (g : ℕ) : 0 < binaryOverflow g := by
  rw [binaryOverflow_eq]
  exact Nat.ceil_pos.mpr (by positivity [scale_pos (g : ℤ)])

@[simp] theorem binaryRadix_eq (g : ℕ) : binaryRadix g = branchCount g := by
  simp [binaryRadix, branchCount]

@[simp] theorem binaryRootCopies_eq (g : ℕ) : binaryRootCopies g = rootCopyBound g := by
  have hb : (0 : ℝ) < binaryOverflow g := by exact_mod_cast binaryOverflow_pos g
  have hY : 0 < 4 ^ g * binaryOverflow g := Nat.mul_pos (by positivity) (binaryOverflow_pos g)
  rw [binaryRootCopies, rootCopyBound, overflowConstant, disorderConstant, ← binaryOverflow_eq]
  have hF : scale (g : ℤ) = (6 : ℝ) ^ g / 4 ^ g := by
    rw [scale, zpow_natCast, div_pow, show (6 : ℝ) = 3 * 2 by norm_num,
      show (4 : ℝ) = 2 * 2 by norm_num, mul_pow, mul_pow]
    field_simp
  have hF2 : scale (g : ℤ) ^ 2 = (9 : ℝ) ^ g / 4 ^ g := by
    rw [scale, zpow_natCast, div_pow, div_pow, ← pow_mul, ← pow_mul, mul_comm g 2, pow_mul,
      pow_mul]
    norm_num
  have he : 1 + 3 * (2 * (15 * scale (g : ℤ) ^ 2 + scale (g : ℤ))) / (2 * (binaryOverflow g : ℝ)) =
      1 + ((3 * (15 * 9 ^ g + 6 ^ g) : ℕ) : ℝ) / ((4 ^ g * binaryOverflow g : ℕ) : ℝ) := by
    rw [hF2, hF]
    have h4 : (0 : ℝ) < 4 ^ g := by positivity
    push_cast
    field_simp
  rw [he, add_comm (1 : ℝ), Nat.ceil_add_one (by positivity), ceil_natCast_div hY, add_comm]

def binaryCutoff (q : ℕ) : ℕ :=
  (1 + 8 * binaryRootCopies (7*q) * binaryRadix (7*q)) ^ q

@[simp] theorem binaryCutoff_eq (q : ℕ) : binaryCutoff q = arrayCutoff q := by
  simp [binaryCutoff, arrayCutoff]

def binaryGrowth (n q : ℕ) : ℕ :=
  if q = 0 then 1 else Nat.nthRoot q (n-1) + 1

theorem binaryGrowth_le_iff {n q k : ℕ} (hn : 0 < n) (hq : 0 < q) :
    binaryGrowth n q ≤ k ↔ n ≤ k^q := by
  rw [binaryGrowth, ite_eq_right hq.ne', Nat.succ_le_iff, Nat.nthRoot_lt_iff hq.ne']
  omega

theorem binaryGrowth_eq {n q : ℕ} (hn : 0 < n) (hq : 0 < q) :
    binaryGrowth n q = epochGrowth n q := by
  obtain ⟨_, hp, _⟩ := epochGrowth_bounds hn hq
  refine le_antisymm ((binaryGrowth_le_iff hn hq).mpr hp) ?_
  have hk' : n ≤ binaryGrowth n q ^ q := (binaryGrowth_le_iff hn hq).mp le_rfl
  let k := binaryGrowth n q
  have hn' : 0 ≤ (n : ℝ) := by positivity
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  have hk'' : (n : ℝ) ≤ (k : ℝ) ^ q := by exact_mod_cast hk'
  have he := Real.rpow_le_rpow hn' hk'' (show 0 ≤ 1 / (q : ℝ) by positivity)
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg k), mul_one_div,
    div_self hq'.ne', Real.rpow_one] at he
  exact Nat.ceil_le.mpr he

theorem binaryGrowth_le {n q : ℕ} (hq : 0 < q) : binaryGrowth n q ≤ max 1 n := by
  cases n with
  | zero => simp [binaryGrowth, hq.ne', Nat.nthRoot_zero_right]
  | succ n =>
    apply (binaryGrowth_le_iff (Nat.succ_pos _) hq).mpr
    exact (le_max_right 1 _).trans (by
      simpa only [pow_one] using (pow_le_pow_right₀ (le_max_left 1 (n+1)) (show 1 ≤ q by omega)))

def depthFits (g N h : ℕ) : Prop := 0 < h ∧ N * 2 ^ (g*h) ≤ 3 ^ (g*h)
instance (g N h : ℕ) : Decidable (depthFits g N h) := inferInstanceAs (Decidable (_ ∧ _))

theorem depthFits_iff (g N h : ℕ) : depthFits g N h ↔ 0 < h ∧ (N : ℝ) ≤ scale (g : ℤ) ^ h := by
  rw [depthFits, ← scale_nat_mul]
  have he : (↑g : ℤ) * ↑h = (↑(g*h) : ℤ) := by push_cast; rfl
  rw [he, scale, zpow_natCast, div_pow, le_div_iff₀ (by positivity)]
  exact and_congr_right (fun _ => by exact_mod_cast Iff.rfl)

theorem depthFits_exists {g : ℕ} (hg : 0 < g) (N : ℕ) : ∃ h, depthFits g N h :=
  (exists_batchDepth hg N).imp fun h => (depthFits_iff g N h).mpr

def binaryDepth (g N : ℕ) : ℕ :=
  if hg : 0 < g then Nat.find (depthFits_exists hg N) else 1

@[simp] theorem binaryDepth_eq (g N : ℕ) : binaryDepth g N = batchDepth g N := by
  by_cases hg : 0 < g
  · rw [binaryDepth, batchDepth, dite_eq_left hg, dite_eq_left hg]
    exact le_antisymm
      (Nat.find_min' (depthFits_exists hg N) ((depthFits_iff ..).mpr (Nat.find_spec (exists_batchDepth hg N))))
      (Nat.find_min' (exists_batchDepth hg N) ((depthFits_iff ..).mp (Nat.find_spec (depthFits_exists hg N))))
  · simp [binaryDepth, batchDepth, hg]

theorem binaryDepth_le {g N : ℕ} (hg : 0 < g) : binaryDepth g N ≤ 2 * N.size + 1 := by
  rw [binaryDepth, dite_eq_left hg]
  apply Nat.find_min'
  apply (depthFits_iff ..).mpr
  refine ⟨by omega, ?_⟩
  have hf : 1 ≤ scale (g : ℤ) := by
    have he := scale_strictMono.monotone (Int.natCast_nonneg g)
    simpa [scale] using he
  have hd : scale (2 * (N.size : ℤ)) = scale (1 : ℤ) ^ (2 * N.size) := by
    rw [← scale_nat_mul]; push_cast; ring_nf
  calc
    (N : ℝ) ≤ (2 : ℝ)^N.size := by exact_mod_cast (Nat.lt_size_self N).le
    _ ≤ scale (2 * (N.size : ℤ)) := dyadic_le_scale _
    _ ≤ scale (g : ℤ) ^ (2 * N.size + 1) := by
      rw [hd]
      exact (pow_le_pow_left₀ (scale_pos _).le
        (scale_strictMono.monotone (by exact_mod_cast (show 1 ≤ g from hg) : (1 : ℤ) ≤ g)) _).trans
        (pow_le_pow_right₀ hf (Nat.le_succ _))

def binaryReservation (g s : ℕ) (b : Batch) : ℕ :=
  binaryRootCopies g * binaryRadix g ^ binaryDepth g (b.capacity s)

@[simp] theorem binaryReservation_eq (g s : ℕ) (b : Batch) :
    binaryReservation g s b = reservation g s b := by simp [binaryReservation, reservation]

def addDistance (a b : BinaryDistance) : BinaryDistance :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den⟩

def zeroDistance : BinaryDistance := ⟨0, 1⟩

theorem addDistance_den {a b : BinaryDistance} (ha : 0 < a.den) (hb : 0 < b.den) :
    0 < (addDistance a b).den := Nat.mul_pos ha hb

theorem addDistance_value {a b : BinaryDistance} (ha : 0 < a.den) (hb : 0 < b.den) :
    (addDistance a b).value = a.value + b.value := by
  have ha' : (a.den : ℚ) ≠ 0 := by exact_mod_cast ha.ne'
  have hb' : (b.den : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
  unfold addDistance BinaryDistance.value
  push_cast
  field_simp

theorem binaryDistance_zero_iff (a : BinaryDistance) (ha : 0 < a.den) :
    a.num = 0 ↔ (a.value : ℝ) = 0 := by
  simp [BinaryDistance.value, ha.ne']

def binaryBand (D : BinaryDistance) : Option (Option ℤ) :=
  if D.den = 0 then none
  else if D.num = 0 then some none
  else (roundBinary D D.width).map fun k =>
    some (if (binaryScale k).le D then k else k-1)

theorem binaryBand_eq (D : BinaryDistance) (hden : 0 < D.den) :
    binaryBand D = some (scaleBand (D.value : ℝ)) := by
  rw [binaryBand, ite_eq_right hden.ne']
  by_cases hn : D.num = 0
  · rw [ite_eq_left hn, (binaryDistance_zero_iff D hden).mp hn]
    rw [scaleBand_none.mpr le_rfl]
  · have hf := BinaryDistance.fits_of_width (le_refl D.width) hden
    have ⟨hlo,hhi⟩ := binary_ratio_bounds (Nat.pos_of_ne_zero hn) hden hf.2.1 hf.2.2
    have hp : 0 < (D.value : ℝ) := by
      simp [BinaryDistance.value, hn, hden.ne', Nat.pos_iff_ne_zero]
    have hcast : (D.value : ℝ) = (D.num : ℝ) / D.den := by simp [BinaryDistance.value]
    let k := roundUp (D.value : ℝ) hp
    have he : (binaryScale k).le D = true ↔ scale k = (D.value : ℝ) := by
      rw [BinaryDistance.le_iff _ _ (binaryScale_den_pos k) hden]
      have h := (roundUp_spec (D.value : ℝ) hp).2
      change (D.value : ℝ) ≤ scale k at h
      rw [← ratScale_cast k] at h ⊢
      exact ⟨fun h' => le_antisymm (by exact_mod_cast h') h, fun h' => by exact_mod_cast h'.le⟩
    rw [ite_eq_right hn, roundBinary_eq _ _ hden, roundRational_eq hp (hcast ▸ hlo) (hcast ▸ hhi),
      scaleBand, dite_eq_left hp, Option.map_some]
    change some (some (if (binaryScale k).le D = true then k else k-1)) =
      some (some (if scale k = (D.value : ℝ) then k else k-1))
    simp only [he]

end DeterministicInsertion.Extension
