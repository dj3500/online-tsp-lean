module

public import DeterministicInsertion.Account
public import DeterministicInsertion.ChartFailures

/-! Mark displacement, packing, and exit charging bounds. -/

@[expose] public section

open Set
open scoped BigOperators

namespace DeterministicInsertion

variable {α : Type*} [PseudoMetricSpace α]

theorem defect_displacement (a p x a' p' x' : α) :
    defect a p x ≤ defect a' p' x' + 2 * (dist a a' + dist p p' + dist x x') := by
  have h₀ := dist_triangle4 a a' p' p
  have h₁ := dist_triangle4 p p' x' x
  have h₂ := dist_triangle4 a' a x x'
  rw [dist_comm p' p] at h₀
  rw [dist_comm x' x] at h₁
  rw [dist_comm a' a] at h₂
  unfold defect
  linarith

theorem mark_only_endpoints {a x y a' x' y' : α} {r δ : ℝ}
    (hdefect : defect a' y' x' ≤ δ)
    (hclose : dist a x + δ + 2 * (dist a a' + dist y y' + dist x x') ≤ 2 * r)
    (ha : y ≠ a → r < dist a y) (hx : y ≠ x → r < dist y x) : y = a ∨ y = x := by
  by_contra! h
  have hp := defect_displacement a y x a' y' x'
  unfold defect at hp hdefect
  linarith [ha h.1, hx h.2]

theorem marked_defect_of_comparison {a p x : α} (d : dist a p ≤ dist a x) :
    dist p x ≤ defect a x p := by
  unfold defect
  rw [dist_comm x p]
  linarith

theorem marked_defect_of_reverse_comparison {a p x : α} (d : dist a x ≤ dist a p) :
    dist p x ≤ defect a p x := by unfold defect; linarith

theorem ChartOn.card_near_site {f : α → ℝ} {S : Set α} {h : ℝ} (hh : 0 < h)
    (hf : ChartOn f S (ε * h)) {z : α} (hz : z ∈ S) (T : Finset α)
    (hT : ∀ x ∈ T, x ∈ S ∧ dist z x ≤ 16 * h)
    (hsep : (↑T : Set α).Pairwise fun x y => h < dist x y) :
    T.card ≤ 40 := by
  let d : ℝ := (99 / 100) * h
  let coord := fun x => (f x - f z) / d
  let bin := fun x => ⌊coord x⌋
  have hd : 0 < d := mul_pos (by norm_num) hh
  have he : ε * h = h / 100000000 := by unfold ε; ring
  have hmaps : MapsTo bin (↑T : Set α) (↑(Finset.Icc (-17 : ℤ) 17) : Set ℤ) := by
    intro x hx
    have h₀ := (hf.bounds hz (hT x hx).1).1
    have h₁ := (hT x hx).2
    have ht : -17 ≤ coord x ∧ coord x ≤ 17 := by
      dsimp [coord]
      exact ⟨(le_div_iff₀ hd).mpr (by dsimp [d]; linarith [le_abs_self (f z - f x)]),
        (div_le_iff₀ hd).mpr (by dsimp [d]; linarith [neg_abs_le (f z - f x)])⟩
    apply Finset.mem_Icc.mpr
    refine ⟨Int.le_floor.mpr (by exact_mod_cast ht.1), ?_⟩
    have hle := (Int.floor_le (coord x)).trans ht.2
    exact_mod_cast hle
  have hinj : InjOn bin (↑T : Set α) := by
    intro x hx y hy hxy
    by_contra! hne
    have hfar := hsep hx hy hne
    have hx₀ := Int.floor_le (coord x)
    have hx₁ := Int.lt_floor_add_one (coord x)
    have hy₀ := Int.floor_le (coord y)
    have hy₁ := Int.lt_floor_add_one (coord y)
    change ⌊coord x⌋ = ⌊coord y⌋ at hxy
    rw [hxy] at hx₀ hx₁
    have hlt : |coord x - coord y| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
    have hmul := mul_lt_mul_of_pos_right hlt hd
    have heq : |coord x - coord y| * d = |f x - f y| := by
      calc
        |coord x - coord y| * d = |(coord x - coord y) * d| := by
          rw [abs_mul, abs_of_pos hd]
        _ = |f x - f y| := by
          dsimp [coord]
          rw [sub_mul, div_mul_cancel₀ _ (ne_of_gt hd), div_mul_cancel₀ _ (ne_of_gt hd)]
          congr 1
          ring
    rw [heq, one_mul] at hmul
    have hab := (hf.bounds (hT x hx).1 (hT y hy).1).2
    dsimp [d] at hmul
    linarith
  exact (Finset.card_le_card_of_injOn bin hmaps hinj).trans (by norm_num [Int.card_Icc])

theorem displacement_charge {ι : Type*} (I : Finset ι) (level : ι → ℤ)
    {δ : ℝ} (hδ : 0 ≤ δ) (hcut : ∀ i ∈ I, scale (level i) < 20 * δ)
    (hcap : ∀ j, (I.filter fun i => level i = j).card ≤ 80) :
    ∑ i ∈ I, scale (level i) ≤ 4800 * δ := by
  let J := I.image level
  have hj : ∀ j ∈ J, scale j < 20 * δ := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    exact hcut i hi
  have hsplit := Finset.sum_fiberwise_eq_sum_filter I J level (fun i => scale (level i))
  rw [Finset.filter_eq_self.mpr (fun i hi => Finset.mem_image_of_mem level hi)] at hsplit
  rw [← hsplit]
  calc
    _ ≤ ∑ j ∈ J, 80 * scale j := by
      refine Finset.sum_le_sum fun j _ => ?_
      calc
        _ = ∑ _ ∈ I.filter (fun i => level i = j), scale j :=
          Finset.sum_congr rfl fun i hi => congrArg scale (Finset.mem_filter.mp hi).2
        _ ≤ _ := by
          simpa using mul_le_mul_of_nonneg_right
            (show ((I.filter fun i => level i = j).card : ℝ) ≤ 80 by exact_mod_cast (hcap j))
            (scale_pos j).le
    _ = 80 * ∑ j ∈ J, scale j := (Finset.mul_sum ..).symm
    _ ≤ _ := by linarith [sum_scale_below J (show 0 ≤ 20 * δ by positivity) hj]

theorem closed_walk_diameter {γ : ℝ → α} {L : ℝ} (hclose : γ 0 = γ L)
    (hγ : ∀ a ∈ Icc (0 : ℝ) L, ∀ b ∈ Icc (0 : ℝ) L, dist (γ a) (γ b) ≤ |a - b|)
    {x y : α} (hx : x ∈ γ '' Icc 0 L) (hy : y ∈ γ '' Icc 0 L) :
    dist x y ≤ L / 2 := by
  obtain ⟨u, hu, rfl⟩ := hx
  obtain ⟨v, hv, rfl⟩ := hy
  wlog huv : u ≤ v generalizing u v
  · rw [dist_comm]
    exact this v hv u hu (le_of_not_ge huv)
  have hL : 0 ≤ L := hv.1.trans hv.2
  have h₀ := hγ u hu v hv
  rw [abs_of_nonpos (sub_nonpos.mpr huv)] at h₀
  have h₁ := hγ u hu 0 ⟨le_rfl, hL⟩
  have h₂ := hγ L ⟨hL, le_rfl⟩ v hv
  rw [sub_zero, abs_of_nonneg hu.1, hclose] at h₁
  rw [abs_of_nonneg (sub_nonneg.mpr hv.2)] at h₂
  linarith [dist_triangle (γ u) (γ L) (γ v)]

theorem exit_packet_cost {ι : Type*} {γ : ℝ → α} (hγ : Continuous γ) {L K B : ℝ}
    (hL : 0 ≤ L) (hK : 1 ≤ K)
    (hLipschitz : ∀ a ∈ Icc (0 : ℝ) L, ∀ b ∈ Icc (0 : ℝ) L, dist (γ a) (γ b) ≤ |a - b|)
    (J : Finset ℤ) (A T : ℤ → Finset α) (E : Finset ι) (cost : ι → ℝ)
    (dest : ι → (Σ _ : ℤ, α)) (hinj : InjOn dest (↑E : Set ι))
    (hdest : ∀ i ∈ E, (dest i).1 ∈ J ∧ (dest i).2 ∈ T (dest i).1)
    (hcost : ∀ i ∈ E, cost i ≤ 150 * scale (dest i).1)
    (hT : ∀ j ∈ J, ∀ z ∈ T j, z ∈ γ '' Icc 0 L)
    (hsep : ∀ j ∈ J, (↑(T j) : Set α).Pairwise fun x y => (2 / 3) * scale j < dist x y)
    (hnear : ∀ j ∈ J, ∀ z ∈ T j, ∃ a ∈ A j, dist a z ≤ K * scale j)
    (hbudget : ∑ j ∈ J, scale j * (A j).card ≤ B * L)
    (k : ℕ) (hk : 2 * K + 1 ≤ (1 / 16) * scale k) :
    ∑ i ∈ E, cost i ≤ 1200 * ((k : ℝ) + (2 * K + 1) * B) * L := by
  classical
  have hp := enlargement hγ hL hK hLipschitz J A T hT hsep hnear k hk
  have hpacket : ∑ i ∈ E, cost i ≤ 150 * ∑ j ∈ J, scale j * (T j).card := by
    calc
      _ ≤ ∑ p ∈ J.sigma T, 150 * scale p.1 := by
        refine Finset.sum_le_sum_of_injOn dest hinj ?_ hcost ?_
        · intro p hp
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
          exact Finset.mem_sigma.mpr (hdest i hi)
        · exact fun p _ _ => mul_nonneg (by norm_num) (scale_pos p.1).le
      _ = _ := by
        rw [Finset.sum_sigma, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by simp [mul_assoc, mul_comm, mul_left_comm]
  have hB := mul_le_mul_of_nonneg_left hbudget (show 0 ≤ 2 * K + 1 by linarith)
  linarith only [hpacket, hp, hB]

end DeterministicInsertion
