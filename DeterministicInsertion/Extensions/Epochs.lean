module

public import DeterministicInsertion.Extensions.Slots

/-! Online batch capacities and the numerical space and length estimates. -/

@[expose] public section

open Finset
open scoped BigOperators Classical

namespace DeterministicInsertion.Extension

structure Batch where
  level : ℤ
  number : ℕ
  used : ℕ
  deriving DecidableEq

def Batch.capacity (s : ℕ) (b : Batch) : ℕ := s ^ b.number

/-- Every later batch is paid for by a different full predecessor. -/
theorem batch_capacity_sum (B : Finset Batch) (s n : ℕ)
    (hused : ∀ b ∈ B, 0 < b.used)
    (hN : ∑ b ∈ B, b.used ≤ n)
    (hdis : Set.InjOn (fun b => (b.level, b.number)) (↑B : Set Batch))
    (hprev : ∀ b ∈ B, b.number ≠ 1 → 1 < b.number ∧
      ∃ c ∈ B, c.level = b.level ∧ c.number + 1 = b.number ∧ c.used = c.capacity s) :
    ∑ b ∈ B, b.capacity s ≤ 2 * s * n := by
  classical
  let F := B.filter (fun b => b.number = 1)
  let R := B.filter (fun b => b.number ≠ 1)
  have fpay : ∑ b ∈ F, b.capacity s ≤ s * n := by
    calc
      _ ≤ ∑ b ∈ F, s * b.used := by
        refine sum_le_sum fun b hb => ?_
        obtain ⟨hbB, hb1⟩ := mem_filter.mp hb
        rw [Batch.capacity, hb1, pow_one]
        exact (mul_one s).symm.trans_le (Nat.mul_le_mul_left _ (hused b hbB))
      _ ≤ s * n := by rw [← mul_sum]; exact Nat.mul_le_mul_left _ ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by simp)).trans hN)
  have hr (b : R) : ∃ c ∈ B, c.level = b.val.level ∧ c.number + 1 = b.val.number ∧ c.used = c.capacity s :=
    (hprev b (mem_filter.mp b.2).1 (mem_filter.mp b.2).2).2
  choose c hc hl hk hu using hr
  have hci : Function.Injective c := by
    intro x y he
    have h₀ := hl x
    have h₁ := hl y
    have hx := hk x
    have hy := hk y
    rw [he] at h₀ hx
    exact Subtype.ext (hdis (mem_filter.mp x.2).1 (mem_filter.mp y.2).1 (Prod.ext (h₀.symm.trans h₁) (hx.symm.trans hy)))
  have rpay : ∑ b ∈ R, b.capacity s ≤ s * n := by
    rw [← sum_attach (s := R) (f := Batch.capacity s)]
    refine (sum_le_sum_of_injOn (g := fun b => s * b.used) (t := B) c hci.injOn ?_ ?_
      (fun _ _ _ => Nat.zero_le _)).trans ?_
    · intro v hv
      obtain ⟨x, _, rfl⟩ := mem_image.mp hv
      exact hc x
    · intro b _
      rw [hu b, Batch.capacity, Batch.capacity, ← hk b, pow_succ, Nat.mul_comm]
    · rw [← mul_sum]
      exact Nat.mul_le_mul_left _ hN
  rw [← sum_filter_add_sum_filter_not B (fun b => b.number = 1)]
  exact (Nat.add_le_add fpay rpay).trans (le_of_eq (by ring))

theorem epoch_length_sum (B : Finset Batch) (q : ℕ) (top : ℤ)
    (hlevels : ∀ b ∈ B, b.level ≤ top)
    (hnumbers : ∀ b ∈ B, 1 ≤ b.number ∧ b.number ≤ q)
    (hdis : Set.InjOn (fun b => (b.level, b.number)) (↑B : Set Batch)) :
    ∑ b ∈ B, scale b.level ≤ 3 * q * scale top := by
  classical
  let J := B.image Batch.level
  have he := sum_fiberwise_eq_sum_filter B J Batch.level (fun b => scale b.level)
  rw [filter_eq_self.mpr fun b hb => mem_image_of_mem _ hb] at he
  rw [← he]
  calc
    _ ≤ ∑ j ∈ J, (q : ℝ) * scale j := by
      refine sum_le_sum fun j hj => ?_
      let S := B.filter (fun b => b.level = j)
      have hsc : S.card ≤ q := by
        have hI : Set.InjOn Batch.number (↑S : Set Batch) := by
          intro a ha b hb he
          exact hdis (mem_filter.mp ha).1 (mem_filter.mp hb).1
            (Prod.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) he)
        have hf : Set.MapsTo Batch.number (↑S : Set Batch) (↑(Icc 1 q) : Set ℕ) :=
          fun b hb => mem_Icc.mpr (hnumbers b (mem_filter.mp hb).1)
        have hc := Finset.card_le_card_of_injOn _ hf hI
        simpa using hc
      have hc : ∑ b ∈ S, scale b.level = (S.card : ℝ) * scale j := by
        rw [← nsmul_eq_mul, ← sum_const]
        exact sum_congr rfl fun b hb => congrArg scale (mem_filter.mp hb).2
      rw [hc]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hsc) (scale_pos j).le
    _ ≤ _ := by
      rw [← mul_sum, mul_comm 3]
      refine (mul_le_mul_of_nonneg_left (sum_scale_at_most J ?_) (Nat.cast_nonneg q)).trans_eq (by ring)
      intro j hj
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hj
      exact hlevels b hb

theorem branchCount_le (g : ℕ) : (branchCount g : ℝ) ≤ 16 * scale g := by
  have hF : 1 ≤ scale (g : ℤ) := by
    simpa [scale] using scale_strictMono.monotone (Int.natCast_nonneg g)
  unfold branchCount preferredCount overflowCount
  push_cast
  have hu := Nat.ceil_lt_add_one (show 0 ≤ (12 : ℝ) * scale g by positivity [scale_pos (g : ℤ)])
  have hv := Nat.ceil_lt_add_one (show 0 ≤ (2 : ℝ) * scale g by positivity [scale_pos (g : ℤ)])
  linarith

theorem branching_power (q : ℕ) (hq : 0 < q) :
    (branchCount (7 * q) : ℝ) ≤ scale (↑(7 * q : ℕ) : ℤ) ^ (1 + 1 / (q : ℝ)) := by
  let F := scale (↑(7 * q : ℕ) : ℤ)
  have hF : 0 < F := scale_pos _
  have h16 : (16 : ℝ) ^ q ≤ F := by
    dsimp [F]
    rw [scale_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num [scale]) _
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  have he : (((16 : ℝ) ^ q) : ℝ) ^ (1 / (q : ℝ)) = 16 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 16),
      mul_one_div, div_self hq'.ne', Real.rpow_one]
  have h : (16 : ℝ) ≤ F ^ (1 / (q : ℝ)) := by
    rw [← he]
    exact Real.rpow_le_rpow (by positivity) h16 (by positivity)
  refine (branchCount_le _).trans ?_
  change 16 * F ≤ F ^ _
  rw [Real.rpow_add hF, Real.rpow_one, mul_comm (16 : ℝ)]
  exact mul_le_mul_of_nonneg_left h hF.le

theorem batch_reservation (q h N s : ℕ) (hq : 0 < q) (hh : 0 < h)
    (hN : 0 < N) (hs : (N : ℝ) ^ (1 / (q : ℝ)) ≤ s)
    (hdepth : scale (↑(7 * q : ℕ) : ℤ) ^ (h - 1) ≤ N) :
    branchCount (7 * q) ^ h ≤ branchCount (7 * q) * s * N := by
  let F := scale (↑(7 * q : ℕ) : ℤ)
  let B := branchCount (7 * q)
  have hF : 0 < F := scale_pos _
  let e := 1 + 1 / (q : ℝ)
  have he : 0 ≤ e := by dsimp [e]; positivity
  have h₀ : (B : ℝ) ≤ F ^ e := branching_power q hq
  have hpow : (B : ℝ) ^ (h - 1) ≤ (N : ℝ) ^ e := by
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) h₀ _).trans ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul hF.le, mul_comm e, Real.rpow_mul hF.le, Real.rpow_natCast]
    exact Real.rpow_le_rpow (by positivity) hdepth he
  have hpow' : (N : ℝ) ^ e ≤ (s : ℝ) * N := by
    rw [Real.rpow_add (by exact_mod_cast hN), Real.rpow_one, mul_comm (s : ℝ)]
    exact mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _)
  have hfin := mul_le_mul_of_nonneg_left (hpow.trans hpow') (Nat.cast_nonneg (α := ℝ) B)
  rw [← pow_succ', Nat.sub_add_cancel hh, ← mul_assoc] at hfin
  exact_mod_cast hfin

/-- The final exponent conversion. `M` includes the constants for copies and branching;
small inputs are handled by the direct arrival-order fallback. -/
theorem absorb_reservation_constant {n M q : ℕ} (hn : 0 < n) (hq : 0 < q)
    {δ : ℝ} (hδ : 3 / (q : ℝ) ≤ δ) (hcut : M ^ q ≤ n)
    {cells : ℕ} (h : (cells : ℝ) ≤ (M : ℝ) * (n : ℝ) ^ (1 + 2 / (q : ℝ))) :
    cells ≤ ⌊(n : ℝ) ^ (1 + δ)⌋₊ := by
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have h₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hroot : (M : ℝ) ≤ (n : ℝ) ^ (1 / (q : ℝ)) := by
    have hpow : (M : ℝ) ^ q ≤ n := by exact_mod_cast hcut
    have h' := Real.rpow_le_rpow (show 0 ≤ (M : ℝ) ^ q by positivity) hpow (show 0 ≤ 1 / (q : ℝ) by positivity)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _), mul_one_div, div_self hq'.ne', Real.rpow_one] at h'
  refine (Nat.le_floor_iff (by positivity)).mpr (h.trans ?_)
  refine (mul_le_mul_of_nonneg_right hroot (Real.rpow_nonneg hn'.le _)).trans ?_
  rw [← Real.rpow_add hn']
  exact Real.rpow_le_rpow_of_exponent_le h₁
    (by linarith only [hδ, show (1 : ℝ) / q + (1 + 2 / q) = 1 + 3 / q by ring])

end DeterministicInsertion.Extension
