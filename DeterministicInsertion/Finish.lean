module

public import DeterministicInsertion.Charges

/-!
# Middle centers and the terminal cost estimate

The cost estimate consumes exit charges. The later `ExitCharges` and `Competitive`
modules construct those charges and bound their source budget.
-/

@[expose] public section

open Set
open scoped BigOperators

namespace DeterministicInsertion

variable {α : Type*} [PseudoMetricSpace α]

structure RegularAt (γ : ℝ → α) (L : ℝ) (S : Set α) (z : α) (R : ℝ) (f : α → ℝ) : Prop where
  start_far : 1024 * R < dist z (γ 0)
  defects : BallDefectBound γ L z (1024 * R) (ε * R / 100)
  chart : ChartOn f (tourBall γ L z (256 * R)) (ε * R)
  centered : f z = 0
  dense : ∀ x ∈ tourBall γ L z (256 * R), ∃ q ∈ S, dist x q ≤ ε * R

theorem RegularAt.reflect {γ : ℝ → α} {L R : ℝ} {S : Set α} {z : α} {f : α → ℝ}
    (h : RegularAt γ L S z R f) : RegularAt γ L S z R (fun x => -f x) :=
  ⟨h.start_far, h.defects, h.chart.reflect, by simp [h.centered], h.dense⟩

private theorem RegularAt.middle_center_right {γ : ℝ → α} {L R : ℝ} {S X : Set α}
    {z v : α} {f : α → ℝ} (h : RegularAt γ L S z R f)
    (hγ : Continuous γ) (hclose : γ 0 = γ L) (hR : 0 < R)
    (hz : z ∈ γ '' Icc 0 L) (hv : v ∈ tourBall γ L z (256 * R))
    (hvfar : 94 * R ≤ dist z v) (hvside : 0 < f v)
    (hX : X ⊆ γ '' Icc 0 L) (hanc : ∀ q ∈ S, ∃ w ∈ X, dist q w ≤ 3 * R) :
    ∃ w ∈ X, dist z w ≤ 24 * R ∧ 0 < f w ∧ f w < f v := by
  have he : ε * R = R / 100000000 := by unfold ε; ring
  have hend : 1024 * R < dist z (γ L) := by rw [← hclose]; exact h.start_far
  obtain ⟨m, hm, hzm⟩ := hz
  have hmz : dist z (γ m) = 0 := by rw [hzm, dist_self]
  obtain ⟨a, b, ha, ham, hmb, hb, H⟩ := exists_ballPassage hγ (R := 20 * R) (p := z)
    hm.1 hm.2 (by linarith [h.start_far]) (by linarith) (by linarith)
  have hmem : ∀ t ∈ Icc a b, γ t ∈ tourBall γ L z (256 * R) := by
    intro t ht
    refine ⟨⟨t, ⟨ha.trans ht.1, ht.2.trans hb⟩, rfl⟩, ?_⟩
    change dist (γ t) z ≤ _
    rw [dist_comm]
    exact (H.inside ht).trans (by linarith)
  have hd := h.defects a b ha hb H.ordered (fun t ht => (H.inside ht).trans (by linarith))
  have hz' : z ∈ tourBall γ L z (256 * R) := by
    exact ⟨⟨m, hm, hzm⟩, show dist z z ≤ _ by rw [dist_self]; linarith⟩
  have H' : BallPassage γ z (8 * ((5 / 2) * R)) a b := by
    rw [show 8 * ((5 / 2) * R) = 20 * R by ring]
    exact H
  have h₀ : ∃ t ∈ Icc a b, dist z (γ t) = 20 * R ∧ 20 * R - ε * R ≤ f (γ t) := by
    rcases le_total (f (γ a)) (f (γ b)) with h₀ | h₀
    · have hends := H'.endpoint_coordinates h.chart hmem hz' h.centered hd h₀ ⟨ham, hmb⟩
        (by linarith) (by linarith)
      refine ⟨b, right_mem_Icc.mpr H.ordered, H.right_eq, ?_⟩
      linarith [hends.2]
    · have hends := H'.endpoint_coordinates h.chart.reflect hmem hz'
        (show -f z = 0 by rw [h.centered, neg_zero]) hd (neg_le_neg h₀) ⟨ham, hmb⟩
        (by linarith) (by linarith)
      refine ⟨a, left_mem_Icc.mpr H.ordered, H.left_eq, ?_⟩
      have h' := hends.1
      change -f (γ a) ≤ _ at h'
      linarith
  obtain ⟨t, ht, htfar, htf⟩ := h₀
  obtain ⟨q, hq, htq⟩ := h.dense _ (hmem t ht)
  obtain ⟨w, hw, hqw⟩ := hanc q hq
  have htw := dist_triangle (γ t) q w
  have hzw := dist_triangle z (γ t) w
  rw [htfar] at hzw
  have hw' : w ∈ tourBall γ L z (256 * R) :=
    ⟨hX hw, show dist w z ≤ _ by rw [dist_comm]; linarith⟩
  have hwt := (h.chart.bounds (hmem t ht) hw').1
  have hzw' := (h.chart.bounds hz' hw').1
  have hzv := (h.chart.bounds hz' hv).2
  rw [h.centered, zero_sub, abs_neg] at hzw' hzv
  rw [abs_of_pos hvside] at hzv
  exact ⟨w, hw, by linarith, by linarith [le_abs_self (f (γ t) - f w)],
    by linarith [le_abs_self (f w)]⟩

theorem RegularAt.middle_center {γ : ℝ → α} {L R : ℝ} {S X : Set α} {z v : α} {f : α → ℝ}
    (h : RegularAt γ L S z R f) (hγ : Continuous γ) (hclose : γ 0 = γ L) (hR : 0 < R)
    (hz : z ∈ γ '' Icc 0 L) (hv : v ∈ tourBall γ L z (256 * R))
    (hvfar : 94 * R ≤ dist z v)
    (hX : X ⊆ γ '' Icc 0 L) (hanc : ∀ q ∈ S, ∃ w ∈ X, dist q w ≤ 3 * R) :
    ∃ w ∈ X, dist z w ≤ 24 * R ∧ ((f z < f w ∧ f w < f v) ∨ (f v < f w ∧ f w < f z)) := by
  have hzn : z ∈ tourBall γ L z (256 * R) :=
    ⟨hz, show dist z z ≤ _ by rw [dist_self]; linarith⟩
  have hne := h.chart.distinguishes hzn hv (by
    have he : ε * R = R / 100000000 := by unfold ε; ring
    linarith)
  rw [h.centered] at hne
  rcases hne.lt_or_gt with hp | hn
  · obtain ⟨w, hw, hwd, hwnd, hwf⟩ := h.middle_center_right hγ hclose hR hz hv hvfar hp hX hanc
    exact ⟨w, hw, hwd, Or.inl ⟨by simpa only [h.centered] using hwnd, hwf⟩⟩
  · obtain ⟨w, hw, hwd, hwnd, hwf⟩ :=
      h.reflect.middle_center_right hγ hclose hR hz hv hvfar (neg_pos.mpr hn) hX hanc
    exact ⟨w, hw, hwd, Or.inr ⟨neg_lt_neg_iff.mp hwf, by rw [h.centered]; exact neg_pos.mp hwnd⟩⟩

noncomputable def cycleLength {n : ℕ} (p : Fin (n + 1) → α) : ℝ :=
  (∑ i : Fin n, dist (p i.castSucc) (p i.succ)) + dist (p (Fin.last n)) (p 0)

theorem competitive_of_exit_packets {γ : ℝ → α} (hγ : Continuous γ)
    {L K B : ℝ} (hL : 0 ≤ L) (hK : 1 ≤ K) (hclose : γ 0 = γ L)
    (hLipschitz : ∀ a ∈ Icc (0 : ℝ) L, ∀ b ∈ Icc (0 : ℝ) L, dist (γ a) (γ b) ≤ |a - b|)
    {n : ℕ} (p : Fin (n + 1) → α) (hp : ∀ i, p i ∈ γ '' Icc 0 L)
    (J : Finset ℤ) (A T : ℤ → Finset α)
    (dest : Fin n → (Σ _ : ℤ, α)) (hinj : Function.Injective dest)
    (hdest : ∀ i, (dest i).1 ∈ J ∧ (dest i).2 ∈ T (dest i).1)
    (hcost : ∀ i, dist (p i.castSucc) (p i.succ) ≤ 150 * scale (dest i).1)
    (hT : ∀ j ∈ J, ∀ z ∈ T j, z ∈ γ '' Icc 0 L)
    (hsep : ∀ j ∈ J, (↑(T j) : Set α).Pairwise fun x y => (2 / 3) * scale j < dist x y)
    (hnear : ∀ j ∈ J, ∀ z ∈ T j, ∃ a ∈ A j, dist a z ≤ K * scale j)
    (hbudget : ∑ j ∈ J, scale j * (A j).card ≤ B * L)
    (k : ℕ) (hk : 2 * K + 1 ≤ (1 / 16) * scale k) :
    cycleLength p ≤ (1200 * ((k : ℝ) + (2 * K + 1) * B) + 1 / 2) * L := by
  have hmain := exit_packet_cost hγ hL hK hLipschitz J A T Finset.univ
    (fun i => dist (p i.castSucc) (p i.succ)) dest hinj.injOn
    (fun i _ => hdest i) (fun i _ => hcost i) hT hsep hnear hbudget k hk
  have hlast := closed_walk_diameter hclose hLipschitz (hp (Fin.last n)) (hp 0)
  unfold cycleLength
  linarith

end DeterministicInsertion
