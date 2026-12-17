module

public import DeterministicInsertion.Orientation

/-! The chart-failure bound with variable precision, including levels above the tour length. -/

@[expose] public section

open Set
open scoped BigOperators Classical

namespace DeterministicInsertion

theorem scale_add (i j : ℤ) : scale (i + j) = scale i * scale j := by
  simp only [scale, zpow_add₀ (by norm_num : (3 / 2 : ℝ) ≠ 0)]

theorem scale_sub (i j : ℤ) : scale (i - j) = scale i / scale j := by
  rw [eq_div_iff (scale_pos j).ne', ← scale_add, sub_add_cancel]

theorem scale_nat_mul (i : ℤ) (n : ℕ) : scale (i * n) = scale i ^ n := by
  simp only [scale, zpow_mul, zpow_natCast]

namespace Extension

noncomputable def precision (m : ℕ) : ℝ := ε / 2 ^ m

theorem precision_pos (m : ℕ) : 0 < precision m := div_pos ε_pos (by positivity)

theorem precision_le_one (m : ℕ) : precision m ≤ 1 := by
  apply (div_le_iff₀ (by positivity)).mpr
  have h : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
  norm_num [ε] at *
  linarith

noncomputable def chartConstant (a : ℕ) : ℝ :=
  8 * (scale a * (30 + a) + (8192 * scale a + 1) * (18903 / ε))

theorem chartConstant_pos (a : ℕ) : 0 < chartConstant a := by
  unfold chartConstant
  have := scale_pos a
  have := ε_pos
  positivity

variable {α : Type*} [PseudoMetricSpace α]

def ChartFailure (F : TourFrame α) (m : ℕ) (j : ℤ) (z : α) : Prop :=
  ¬ ∃ f, ChartOn f (F.domain z j) (precision m * scale j)

private theorem resolution_bound (m : ℕ) :
    4096 ≤ (precision m / 10000) * scale (↑(90 + 2 * m : ℕ) : ℤ) := by
  have h₂ : (2 : ℝ) ^ m ≤ scale (2 * (m : ℤ)) := by
    rw [scale_nat_mul]
    apply pow_le_pow_left₀ (by norm_num)
    norm_num [scale]
  have h₉₀ : (4096 : ℝ) ≤ ε / 10000 * scale 90 := by norm_num [ε, scale]
  have he : (↑(90 + 2 * m : ℕ) : ℤ) = 90 + 2 * (m : ℤ) := by push_cast; rfl
  rw [he, scale_add]
  have hdiv : 1 ≤ scale (2 * (m : ℤ)) / (2 : ℝ) ^ m :=
    (one_le_div (by positivity)).mpr h₂
  calc
    (4096 : ℝ) ≤ ε / 10000 * scale 90 := h₉₀
    _ ≤ (ε / 10000 * scale 90) * (scale (2 * (m : ℤ)) / 2 ^ m) :=
      le_mul_of_one_le_right (by positivity [ε_pos, scale_pos (90 : ℤ)]) hdiv
    _ = _ := by unfold precision; ring

private theorem price_weight (G : ℝ → ℝ) {L η c : ℝ} (hη : 0 < η) (hc : 0 < c)
    (h₀ : ∀ s, 0 < s → 0 ≤ G s) (hL : ∀ s, 0 < s → G s ≤ L)
    (hm : AntitoneOn G (Ioi 0)) (J : Finset ℤ) (k : ℕ)
    (hk : 4096 ≤ η / 10000 * scale k) (v : ℤ → ℕ)
    (h : ∀ j ∈ J,
      (η * scale j / c) * v j ≤ G (η * scale j / 10000) - G (4096 * scale j)) :
    ∑ j ∈ J, scale j * v j ≤ (c / η) * k * L := by
  have hsum : ∑ j ∈ J, (η / c) * (scale j * v j) ≤
      ∑ j ∈ J, (G (η / 10000 * scale j) - G (4096 * scale j)) := by
    refine Finset.sum_le_sum fun j hj => ?_
    convert h j hj using 1 <;> ring_nf
  rw [← Finset.mul_sum] at hsum
  have ht := hsum.trans (sum_rescaled_price_drops G h₀ hL hm
    (div_pos hη (by norm_num)) (by norm_num : 0 < (4096 : ℝ)) J k hk)
  have hu := mul_le_mul_of_nonneg_left ht (div_nonneg hc.le hη.le)
  have he : (c / η) * (η / c) = 1 := by field_simp
  simpa only [← mul_assoc, he, one_mul] using hu

theorem sparse_chart_failures (F : TourFrame α) (m : ℕ) (J : Finset ℤ) (Z : ℤ → Finset α)
    (hZ : ∀ j ∈ J, ∀ z ∈ Z j, z ∈ F.sites)
    (hsep : ∀ j ∈ J, (↑(Z j) : Set α).Pairwise fun x y => 4096 * scale j < dist x y)
    (hfail : ∀ j ∈ J, ∀ z ∈ Z j, ChartFailure F m j z) :
    ∑ j ∈ J, scale j * (Z j).card ≤ (18903 / ε) * ((m : ℝ) + 1) * 2 ^ m * F.length := by
  classical
  let η := precision m
  have hη : 0 < η := precision_pos m
  have hηR (j : ℤ) : η * scale j ≤ scale j :=
    (mul_le_mul_of_nonneg_right (precision_le_one m) (scale_pos j).le).trans_eq (one_mul _)
  let near := fun j => (Z j).filter fun z => dist z (F.walk 0) ≤ 1024 * scale j
  let far := fun j => (Z j).filter fun z => 1024 * scale j < dist z (F.walk 0)
  let bent := fun j => (far j).filter fun z =>
    ¬ BallDefectBound F.walk F.length z (1024 * scale j) (η * scale j / 100)
  let straight := fun j => (far j).filter fun z =>
    BallDefectBound F.walk F.length z (1024 * scale j) (η * scale j / 100)
  let k := 90 + 2 * m
  have hnear : ∑ j ∈ J, scale j * (near j).card ≤ 3 * (F.length / η) := by
    let active := J.filter (fun j => (near j).Nonempty)
    have he : ∑ j ∈ active, scale j * (near j).card = ∑ j ∈ J, scale j * (near j).card := by
      refine Finset.sum_subset (Finset.filter_subset _ _) fun j hj hn => ?_
      have h := Finset.not_nonempty_iff_eq_empty.mp (fun hn' => hn (Finset.mem_filter.mpr ⟨hj, hn'⟩))
      simp [h]
    have hbound (j : ℤ) (hj : j ∈ active) : scale j ≤ F.length / η := by
      obtain ⟨hz, z, hzn⟩ := Finset.mem_filter.mp hj
      have hf := hfail j hz z (Finset.mem_filter.mp hzn).1
      apply le_of_lt
      apply (lt_div_iff₀ hη).mpr
      by_contra! h
      apply hf
      refine ⟨fun _ => 0, ?_⟩
      intro x hx y hy
      have hd := closed_walk_diameter F.closed F.speed hx.1 hy.1
      simpa only [sub_self, abs_zero, sub_zero, abs_of_nonneg dist_nonneg] using
        hd.trans (by linarith [F.nonneg, mul_comm (scale j) η])
    rw [← he]
    exact near_start_weight (div_nonneg F.nonneg hη.le) active near hbound
      (fun j hj => (hsep j (Finset.mem_filter.mp hj).1).mono (Finset.filter_subset _ _))
      (fun j _ z hz => (Finset.mem_filter.mp hz).2)
  obtain ⟨hPn, hPbd, hPm⟩ := walk_partitionPrices F.walk F.nonneg F.speed
  obtain ⟨hHn, hHbd, hHm⟩ := walk_coverPrices F.walk F.nonneg F.speed
  have hb : ∑ j ∈ J, scale j * (bent j).card ≤ (200 / η) * k * F.length := by
    refine price_weight (partitionPrice F.walk F.length) hη (by norm_num)
      (fun s hs => (hPbd s hs).1) (fun s hs => (hPbd s hs).2) hPm J k (resolution_bound m) _ ?_
    intro j hj
    exact bend_price_drop_at (mul_pos hη (scale_pos j)) (hηR j) (bent j)
      ((hsep j hj).mono ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)))
      (fun z hz => by rw [← F.closed]; exact (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).2)
      (fun z hz => (Finset.mem_filter.mp hz).2)
      (hPn _ (by positivity [scale_pos j]))
  have hw : ∑ j ∈ J, scale j * (straight j).card ≤ (10 / η) * k * F.length := by
    refine price_weight (coverPrice (F.walk '' Icc 0 F.length)) hη (by norm_num)
      (fun s hs => (hHbd s hs).1) (fun s hs => (hHbd s hs).2) hHm J k (resolution_bound m) _ ?_
    intro j hj
    have hm {z : α} (hz : z ∈ straight j) := Finset.mem_filter.mp (Finset.mem_filter.mp hz).1
    exact chart_failure_drop_at F.continuous (mul_pos hη (scale_pos j)) (hηR j) (straight j)
      ((hsep j hj).mono ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)))
      (fun z hz => F.visited (hZ j hj z (hm hz).1)) (fun z hz => (hm hz).2)
      (fun z hz => by rw [← F.closed]; exact (hm hz).2)
      (fun z hz => (Finset.mem_filter.mp hz).2) (fun z hz => hfail j hj z (hm hz).1)
      (hHn _ (by positivity [scale_pos j]))
  have htotal : ∑ j ∈ J, scale j * (Z j).card ≤
      ∑ j ∈ J, (scale j * (near j).card + scale j * (bent j).card + scale j * (straight j).card) := by
    refine Finset.sum_le_sum fun j _ => ?_
    have hs : Z j ⊆ near j ∪ bent j ∪ straight j := by
      intro z hz
      by_cases h : dist z (F.walk 0) ≤ 1024 * scale j
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hz, h⟩))))
      have hf : z ∈ far j := Finset.mem_filter.mpr ⟨hz, lt_of_not_ge h⟩
      by_cases hd : BallDefectBound F.walk F.length z (1024 * scale j) (η * scale j / 100)
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hf, hd⟩))
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hf, hd⟩))))
    have hc := (Finset.card_le_card hs).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    have hc' : ((Z j).card : ℝ) ≤ (near j).card + (bent j).card + (straight j).card := by exact_mod_cast hc
    simpa only [mul_add] using mul_le_mul_of_nonneg_left hc' (scale_pos j).le
  simp only [Finset.sum_add_distrib] at htotal
  calc
    _ ≤ (3 + 210 * (k : ℝ)) * (F.length / η) := by
      have he : (3 + 210 * (k : ℝ)) * (F.length / η) =
          3 * (F.length / η) + (200 / η) * k * F.length + (10 / η) * k * F.length := by ring
      rw [he]
      exact htotal.trans (add_le_add (add_le_add hnear hb) hw)
    _ ≤ (18903 * ((m : ℝ) + 1)) * (F.length / η) := by
      apply mul_le_mul_of_nonneg_right _ (div_nonneg F.nonneg hη.le)
      dsimp [k]
      push_cast
      linarith
    _ = _ := by
      dsimp only [η, precision]
      rw [div_div_eq_mul_div]
      ring

private def shift (a : ℕ) : ℤ ↪ ℤ :=
  ⟨fun j => j - a, fun i j he => by change i - (a : ℤ) = j - a at he; omega⟩

theorem shifted_enlargement (F : TourFrame α) (a : ℕ) {K : ℝ} (hK : 1 ≤ K)
    (J : Finset ℤ) (A T : ℤ → Finset α)
    (hT : ∀ j ∈ J, ∀ z ∈ T j, z ∈ F.sites)
    (hsep : ∀ j ∈ J, (↑(T j) : Set α).Pairwise fun x y => (2 / 3) * scale (j - a) < dist x y)
    (hnear : ∀ j ∈ J, ∀ z ∈ T j, ∃ p ∈ A j, dist p z ≤ K * scale (j - a))
    (k : ℕ) (hk : 2 * K + 1 ≤ (1 / 16) * scale k) :
    ∑ j ∈ J, scale j * (T j).card ≤
      8 * (scale a * k * F.length + (2 * K + 1) * ∑ j ∈ J, scale j * (A j).card) := by
  let J' := J.map (shift a)
  let A' := fun i : ℤ => A (i + a)
  let T' := fun i : ℤ => T (i + a)
  have hid (j : ℤ) : shift a j + a = j := sub_add_cancel _ _
  have hp := enlargement F.continuous F.nonneg hK F.speed J' A' T'
    (by intro i hi z hz; obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
        exact F.visited (hT j hj z (by simpa only [T', hid] using hz)))
    (by intro i hi; obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
        rw [show T' (shift a j) = T j by simp only [T', hid]]
        exact hsep j hj)
    (by intro i hi z hz; obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
        obtain ⟨p, hp, hd⟩ := hnear j hj z (by simpa only [T', hid] using hz)
        exact ⟨p, by simpa only [A', hid] using hp, hd⟩) k hk
  dsimp only [J'] at hp
  simp only [Finset.sum_map, A', T', hid] at hp
  have hscale (D : ℤ → Finset α) :
      scale a * ∑ j ∈ J, scale (shift a j) * (D j).card = ∑ j ∈ J, scale j * (D j).card := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← mul_assoc, mul_comm (scale a), ← scale_add, hid]
  have h := mul_le_mul_of_nonneg_left hp (scale_pos a).le
  rw [hscale T] at h
  calc
    _ ≤ _ := h
    _ = _ := by rw [← hscale A]; ring

/-- Theorem `thm:precision` (chart failures at every precision): chart failures at precision
`ε / 2^m`, for arbitrary finite level sets. -/
theorem chart_failure_weight_variable (F : TourFrame α) (m a : ℕ)
    (J : Finset ℤ) (T : ℤ → Finset α)
    (hT : ∀ j ∈ J, ∀ z ∈ T j, z ∈ F.sites)
    (hsep : ∀ j ∈ J, (↑(T j) : Set α).Pairwise fun x y => (2 / 3) * scale (j - a) < dist x y)
    (hfail : ∀ j ∈ J, ∀ z ∈ T j, ChartFailure F m j z) :
    ∑ j ∈ J, scale j * (T j).card ≤ chartConstant a * ((m : ℝ) + 1) * 2 ^ m * F.length := by
  have hnet (j : ℤ) := exists_separated_net (T j)
    (show 0 ≤ 4096 * scale j by positivity [scale_pos j])
  choose Z hZ hZsep hnear using hnet
  have hF : 1 ≤ scale (a : ℤ) := by
    have := scale_strictMono.monotone (Int.natCast_nonneg a)
    simpa [scale] using this
  have hk : 2 * (4096 * scale (a : ℤ)) + 1 ≤ (1 / 16) * scale (↑(30 + a : ℕ) : ℤ) := by
    have h : (8193 : ℝ) ≤ (1 / 16) * scale 30 := by norm_num [scale]
    push_cast
    rw [scale_add]
    linarith [mul_le_mul_of_nonneg_right h (scale_pos a).le]
  have hp := shifted_enlargement F a (show 1 ≤ 4096 * scale (a : ℤ) by linarith)
    J Z T hT hsep (fun j _ z hz => by
      obtain ⟨p, hp, hd⟩ := hnear j z hz
      refine ⟨p, hp, hd.trans_eq ?_⟩
      rw [mul_assoc, mul_comm (scale a), ← scale_add, sub_add_cancel]) (30 + a) hk
  have hs := sparse_chart_failures F m J Z
    (fun j hj z hz => hT j hj z (hZ j hz)) (fun j _ => hZsep j)
    (fun j hj z hz => hfail j hj z (hZ j hz))
  have hm : 1 ≤ ((m : ℝ) + 1) * 2 ^ m :=
    one_le_mul_of_one_le_of_one_le (by linarith [Nat.cast_nonneg (α := ℝ) m]) (one_le_pow₀ (by norm_num))
  have hl := le_mul_of_one_le_right
    (show 0 ≤ scale (a : ℤ) * (30 + (a : ℝ)) * F.length by positivity [scale_pos (a : ℤ), F.nonneg]) hm
  have hK : 2 * (4096 * scale (a : ℤ)) + 1 = 8192 * scale (a : ℤ) + 1 := by ring
  rw [hK] at hp
  push_cast at hp
  have hn := mul_le_mul_of_nonneg_left hs (show 0 ≤ 8192 * scale (a : ℤ) + 1 by positivity [scale_pos (a : ℤ)])
  unfold chartConstant
  nlinarith only [hp, hn, hl]

end Extension

end DeterministicInsertion
