module

public import DeterministicInsertion.PartitionPrice
public import DeterministicInsertion.Charges

/-! Ordered defects pay for simultaneous shortcuts of the fine time partition. -/

@[expose] public section

open Set Finset
open scoped BigOperators

namespace DeterministicInsertion

variable {α : Type*} [PseudoMetricSpace α]

private structure BendPacket {E : Finset (ℝ × ℝ)} {L : ℝ} (M : TimeMesh E L)
    (γ : ℝ → α) (R e : ℝ) (z : α) where
  l : ℕ
  r : ℕ
  lt : l < r
  top : r ≤ M.n
  close : ∀ t ∈ Icc (M.time l) (M.time r), dist z (γ t) ≤ 1024 * R + e / 10000
  saving : e / 200 ≤
    (∑ k ∈ Finset.Ico l r, dist (γ (M.time k)) (γ (M.time (k + 1)))) -
      dist (γ (M.time l)) (γ (M.time r))

private theorem exists_bendPacket {γ : ℝ → α} {R L e : ℝ} {z : α} (he : 0 < e)
    (hend : 1024 * R < dist z (γ L))
    (hb : ¬ BallDefectBound γ L z (1024 * R) (e / 100))
    {E : Finset (ℝ × ℝ)} (M : TimeMesh E L) (hE : ∀ t ∈ E, LegalInterval γ (e / 10000) t) :
    Nonempty (BendPacket M γ R e z) := by
  obtain ⟨a, p, x, ha, hap, hpx, hx, hball, hdef⟩ :
      ∃ a p x, 0 ≤ a ∧ a ≤ p ∧ p ≤ x ∧ x ≤ L ∧
        (∀ t ∈ Icc a x, dist z (γ t) ≤ 1024 * R) ∧ e / 100 < defect (γ a) (γ p) (γ x) := by
    by_contra! h
    exact hb (fun l r hl hr _ hball a p x ha hap hpx hx =>
      h a p x (hl.trans ha) hap hpx (hx.trans hr)
        (fun t ht => hball t ⟨ha.trans ht.1, ht.2.trans hx⟩))
  have hxlt : x < L := lt_of_le_of_ne hx (fun h => (not_le_of_gt hend) (h ▸ hball x ⟨hap.trans hpx, le_rfl⟩))
  obtain ⟨i, hi, hai⟩ := M.floor ⟨ha, (hap.trans hpx).trans_lt hxlt⟩
  obtain ⟨j, hj, hpj⟩ := M.floor ⟨ha.trans hap, hpx.trans_lt hxlt⟩
  obtain ⟨k, hk, hxk⟩ := M.floor ⟨(ha.trans hap).trans hpx, hxlt⟩
  have hlt := fun e he => (hE e he).1
  have hij : i ≤ j := by
    by_contra! h
    have ht := M.time_le hlt h hi.le
    exact (not_lt_of_ge (ht.trans hai.1)) (hap.trans_lt hpj.2)
  have hjk : j ≤ k := by
    by_contra! h
    have ht := M.time_le hlt h hj.le
    exact (not_lt_of_ge (ht.trans hpj.1)) (hpx.trans_lt hxk.2)
  have hround {t : ℝ} {u : ℕ} (hu : u < M.n) (ht : t ∈ Ico (M.time u) (M.time (u + 1))) :
      dist (γ t) (γ (M.time u)) ≤ e / 10000 :=
    (hE _ (M.mem u hu)).2 t ⟨ht.1, ht.2.le⟩ _ ⟨le_rfl, ht.1.trans ht.2.le⟩
  refine ⟨⟨i, k + 1, by omega, hk, ?_, ?_⟩⟩
  · intro t ht
    by_cases hta : t ≤ a
    · have hnear := (hE _ (M.mem i hi)).2 a ⟨hai.1, hai.2.le⟩ t ⟨ht.1, hta.trans hai.2.le⟩
      linarith [dist_triangle z (γ a) (γ t), hball a ⟨le_rfl, hap.trans hpx⟩]
    · by_cases htx : t ≤ x
      · linarith [hball t ⟨le_of_not_ge hta, htx⟩]
      · have hnear := (hE _ (M.mem k hk)).2 x ⟨hxk.1, hxk.2.le⟩ t
          ⟨hxk.1.trans (le_of_not_ge htx), ht.2⟩
        linarith [dist_triangle z (γ x) (γ t), hball x ⟨hap.trans hpx, le_rfl⟩]
  · have hpert := defect_displacement (γ a) (γ p) (γ x) (γ (M.time i)) (γ (M.time j)) (γ (M.time k))
    have hs₀ := M.subpath_le (γ := γ) hij
    have hs₁ := M.subpath_le (γ := γ) hjk
    have hs₂ := M.subpath_le (γ := γ) (Nat.le_succ k)
    let c := fun u => dist (γ (M.time u)) (γ (M.time (u + 1)))
    have ha₀ := sum_Ico_consecutive c hij hjk
    have ha₁ := sum_Ico_consecutive c (hij.trans hjk) (Nat.le_succ k)
    change _ ≤ (∑ u ∈ Finset.Ico i (k + 1), c u) - _
    change _ ≤ ∑ u ∈ Finset.Ico i j, c u at hs₀
    change _ ≤ ∑ u ∈ Finset.Ico j k, c u at hs₁
    change _ ≤ ∑ u ∈ Finset.Ico k (k + 1), c u at hs₂
    unfold defect at hdef hpert
    linarith [hround hi hai, hround hj hpj, hround hk hxk,
      dist_triangle (γ (M.time i)) (γ (M.time k)) (γ (M.time (k + 1)))]

theorem bend_price_drop_at {γ : ℝ → α} {L R e : ℝ} (he : 0 < e) (heR : e ≤ R)
    (Z : Finset α) (hsep : (↑Z : Set α).Pairwise fun x y => 4096 * R < dist x y)
    (hend : ∀ z ∈ Z, 1024 * R < dist z (γ L))
    (hbad : ∀ z ∈ Z, ¬ BallDefectBound γ L z (1024 * R) (e / 100))
    (hne : (partitionCosts γ L (e / 10000)).Nonempty) :
    (e / 200) * Z.card ≤
      partitionPrice γ L (e / 10000) - partitionPrice γ L (4096 * R) := by
  classical
  have hR : 0 < R := he.trans_le heR
  have hdrop : partitionPrice γ L (4096 * R) + (e / 200) * Z.card ≤
      partitionPrice γ L (e / 10000) := by
    refine le_csInf hne ?_
    rintro w ⟨E, hE, rfl⟩
    obtain ⟨M⟩ := exists_timeMesh hE.2
    let P := fun z : Z => Classical.choice
      (exists_bendPacket he (hend z z.2) (hbad z z.2) M hE.1)
    have hdis : (↑Z.attach : Set Z).PairwiseDisjoint (fun z => Finset.Ico (P z).l (P z).r) := by
      intro z _ w _ hne
      refine Finset.disjoint_left.mpr ?_
      intro i hi hj
      have hi' := mem_Ico.mp hi
      have hj' := mem_Ico.mp hj
      have ht {i j : ℕ} (hij : i ≤ j) (hj : j ≤ M.n) : M.time i ≤ M.time j :=
        M.time_le (fun e he => (hE.1 e he).1) hij hj
      have hz := (P z).close (M.time i)
        ⟨ht hi'.1 (hi'.2.le.trans (P z).top), ht hi'.2.le (P z).top⟩
      have hw := (P w).close (M.time i)
        ⟨ht hj'.1 (hj'.2.le.trans (P w).top), ht hj'.2.le (P w).top⟩
      have hd := dist_triangle (↑z : α) (γ (M.time i)) (↑w : α)
      rw [dist_comm (γ (M.time i)) (↑w : α)] at hd
      linarith [hsep z.2 w.2 (fun h => hne (Subtype.ext h))]
    have hlegal (z : Z) : LegalInterval γ (4096 * R) (M.time (P z).l, M.time (P z).r) := by
      refine ⟨M.time_lt (fun e he => (hE.1 e he).1) (P z).lt (P z).top, ?_⟩
      intro a ha b hb
      have ht := dist_triangle (γ a) (↑z : α) (γ b)
      rw [dist_comm (γ a) (↑z : α)] at ht
      linarith [(P z).close a ha, (P z).close b hb]
    have hp := M.merge_intervals hE.1 (by linarith : e / 10000 ≤ 4096 * R) Z.attach
      (fun z => (P z).l) (fun z => (P z).r) (fun z _ => ⟨(P z).lt, (P z).top⟩) hdis
      (fun z _ => hlegal z)
    have hsum : (e / 200) * Z.card ≤ _ := calc
      _ = ∑ _ ∈ Z.attach, e / 200 := by simp [mul_comm]
      _ ≤ _ := sum_le_sum fun z _ => (P z).saving
    linarith
  linarith

theorem bend_price_drop {γ : ℝ → α} {L R : ℝ} (hR : 0 < R)
    (Z : Finset α) (hsep : (↑Z : Set α).Pairwise fun x y => 4096 * R < dist x y)
    (hend : ∀ z ∈ Z, 1024 * R < dist z (γ L))
    (hbad : ∀ z ∈ Z, ¬ BallDefectBound γ L z (1024 * R) (ε * R / 100))
    (hne : (partitionCosts γ L (ε * R / 10000)).Nonempty) :
    (ε * R / 200) * Z.card ≤
      partitionPrice γ L (ε * R / 10000) - partitionPrice γ L (4096 * R) := by
  have hε : ε ≤ 1 := by norm_num [ε]
  exact bend_price_drop_at (mul_pos ε_pos hR)
    ((mul_le_mul_of_nonneg_right hε hR.le).trans_eq (one_mul _)) Z hsep hend hbad hne

theorem bend_weight {γ : ℝ → α} {L : ℝ} (hL : 0 ≤ L)
    (hγ : ∀ a ∈ Icc (0 : ℝ) L, ∀ b ∈ Icc (0 : ℝ) L, dist (γ a) (γ b) ≤ |a - b|)
    (J : Finset ℤ) (Z : ℤ → Finset α)
    (hsep : ∀ j ∈ J, (↑(Z j) : Set α).Pairwise fun x y => 4096 * scale j < dist x y)
    (hend : ∀ j ∈ J, ∀ z ∈ Z j, 1024 * scale j < dist z (γ L))
    (hbad : ∀ j ∈ J, ∀ z ∈ Z j, ¬ BallDefectBound γ L z (1024 * scale j) (ε * scale j / 100)) :
    ∑ j ∈ J, scale j * (Z j).card ≤ (18000 / ε) * L := by
  let F := partitionPrice γ L
  obtain ⟨hne, hbdd, hm⟩ := walk_partitionPrices γ hL hγ
  have hc : 0 < ε / 10000 := div_pos ε_pos (by norm_num)
  have hk : (4096 : ℝ) ≤ (ε / 10000) * scale 90 := by norm_num [ε, scale]
  have ht := sum_rescaled_price_drops F (fun s hs => (hbdd s hs).1) (fun s hs => (hbdd s hs).2)
    hm hc (by norm_num : (0 : ℝ) < 4096) J 90 hk
  have hs : ∑ j ∈ J, (ε / 200) * (scale j * (Z j).card) ≤
      ∑ j ∈ J, (F ((ε / 10000) * scale j) - F (4096 * scale j)) := by
    refine sum_le_sum fun j hj => ?_
    have h := bend_price_drop (γ := γ) (L := L) (scale_pos j) (Z j) (hsep j hj)
      (hend j hj) (hbad j hj) (hne _ (div_pos (mul_pos ε_pos (scale_pos j)) (by norm_num)))
    rw [show ε / 200 * (scale j * (Z j).card) = ε * scale j / 200 * (Z j).card by ring,
      show ε / 10000 * scale j = ε * scale j / 10000 by ring]
    exact h
  rw [← mul_sum] at hs
  have h₀ := hs.trans ht
  norm_num [ε] at h₀ ⊢
  linarith

end DeterministicInsertion
