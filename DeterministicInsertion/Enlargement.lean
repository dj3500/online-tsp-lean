module

public import DeterministicInsertion.Covers

/-! Packing near anchors (Lemma `lem:enlargement` of the paper, `enlargement` here), with the
passage and cover-replacement estimates that it uses (Lemmas `lem:passages` and `lem:replacement`
of the paper). -/

@[expose] public section

open Set
open scoped BigOperators

namespace DeterministicInsertion

variable {α : Type*} [PseudoMetricSpace α]

structure LocalPassage (S : Set α) (p : α) (r : ℝ) where
  path : ℝ → α
  left : ℝ
  right : ℝ
  ordered : left ≤ right
  cont : ContinuousOn path (Icc left right)
  mem : ∀ t ∈ Icc left right, path t ∈ S
  close : ∀ t ∈ Icc left right, dist p (path t) ≤ r
  span : r ≤ dist (path left) (path right)

theorem exists_localPassage (γ : ℝ → α) (hγ : Continuous γ) {L r : ℝ} (hr : 0 < r)
    {a b : ℝ} (ha : a ∈ Icc 0 L) (hb : b ∈ Icc 0 L) (h : r ≤ dist (γ a) (γ b)) :
    Nonempty (LocalPassage (γ '' Icc 0 L) (γ a) r) := by
  let ψ := fun t : ℝ => γ (a + (b - a) * |t|)
  have hψ : Continuous ψ :=
    hγ.comp (continuous_const.add (continuous_const.mul continuous_abs))
  have h₀ : ψ 0 = γ a := by simp [ψ]
  have h₁ : ψ 1 = γ b := by simp [ψ]
  have h₂ : ψ (-1) = γ b := by simp [ψ]
  obtain ⟨l, u, _, _, h0u, hu1, hpass⟩ := exists_ballPassage hψ (p := γ a) (R := r)
    (l := -1) (m := 0) (u := 1) (by norm_num) (by norm_num)
    (by simpa only [h₂] using h) (by simpa only [h₁] using h) (by simpa [h₀] using hr)
  refine ⟨⟨ψ, 0, u, h0u, hψ.continuousOn, ?_, ?_, ?_⟩⟩
  · intro t ht
    have ht1 := ht.2.trans hu1
    have ha0 := mul_nonneg (sub_nonneg.mpr ht1) ha.1
    have hb0 := mul_nonneg ht.1 hb.1
    have haL := mul_nonneg (sub_nonneg.mpr ht1) (sub_nonneg.mpr ha.2)
    have hbL := mul_nonneg ht.1 (sub_nonneg.mpr hb.2)
    refine ⟨a + (b - a) * t, ⟨by nlinarith, by nlinarith⟩, ?_⟩
    simp only [ψ, abs_of_nonneg ht.1]
  · exact fun _ ht => hpass.inside ⟨by linarith [ht.1], ht.2⟩
  · rw [h₀]
    exact hpass.right_eq.ge

theorem coverPrice_passage_packets {ι : Type*} {S : Set α} {s r b : ℝ}
    (I : Finset ι) (A : Finset α) (center : I → α) (radius : I → ℝ)
    (P : ∀ i : I, LocalPassage S (center i) (radius i))
    (hr : 0 ≤ r) (hs : s ≤ b) (hb : 2 * r ≤ b)
    (hsep : ∀ i j : I, i ≠ j → ∀ t ∈ Icc (P i).left (P i).right,
      ∀ u ∈ Icc (P j).left (P j).right, s < dist ((P i).path t) ((P j).path u))
    (hnear : ∀ i : I, ∃ a ∈ A, ∀ t ∈ Icc (P i).left (P i).right,
      dist a ((P i).path t) + s ≤ r)
    (hne : (coverCosts S s).Nonempty) :
    ∑ i ∈ I.attach, dist ((P i).path (P i).left) ((P i).path (P i).right) ≤
      coverPrice S s - coverPrice S b + 2 * r * A.card := by
  classical
  have hle : coverPrice S b +
      (∑ i ∈ I.attach, dist ((P i).path (P i).left) ((P i).path (P i).right)) -
      2 * r * A.card ≤ coverPrice S s := by
    refine le_csInf hne ?_
    rintro w ⟨C, hC, rfl⟩
    let used := fun i : I => C.filter (fun c =>
      ∃ t ∈ Icc (P i).left (P i).right, (P i).path t ∈ c.points)
    let U := I.attach.biUnion used
    have hU : U ⊆ C := by
      intro c hc
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hc
      exact (Finset.mem_filter.mp hi).1
    have hrooms : (↑I.attach : Set I).PairwiseDisjoint used := by
      intro i _ j _ hij
      refine Finset.disjoint_left.mpr ?_
      intro c hci hcj
      obtain ⟨hc, t, ht, htc⟩ := Finset.mem_filter.mp hci
      obtain ⟨_, u, hu, huc⟩ := Finset.mem_filter.mp hcj
      exact (not_le_of_gt (hsep i j hij t ht u hu))
        (((hC.2 c hc).1.2 _ htc _ huc).trans (hC.2 c hc).2)
    have hcost : ∑ i ∈ I.attach, dist ((P i).path (P i).left) ((P i).path (P i).right) ≤
        ∑ c ∈ U, c.cost := by
      rw [Finset.sum_biUnion hrooms]
      refine Finset.sum_le_sum fun i _ => cover_passage_cost (s := s) (P i).ordered (P i).cont ?_
      constructor
      · rintro p ⟨t, ht, rfl⟩
        obtain ⟨c, hc, htc⟩ := hC.1 _ ((P i).mem t ht)
        exact ⟨c, Finset.mem_filter.mpr ⟨hc, t, ht, htc⟩, htc⟩
      · exact fun c hc => hC.2 c (Finset.mem_filter.mp hc).1
    have hreplace : ∀ c ∈ U, ∃ a ∈ A, c.points ⊆ Metric.closedBall a r := by
      intro c hc
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hc
      obtain ⟨hc, t, ht, htc⟩ := Finset.mem_filter.mp hi
      obtain ⟨a, ha, hai⟩ := hnear i
      refine ⟨a, ha, ?_⟩
      intro x hx
      have h₀ := (hC.2 c hc).1.2 _ htc x hx
      have h₁ := (hC.2 c hc).2
      have h₂ := dist_triangle a ((P i).path t) x
      rw [dist_comm a x] at h₂
      change dist x a ≤ r
      linarith [hai t ht]
    have hprice := coverPrice_le_replacing hC hU A id hr hs hb hreplace
    linarith
  linarith

private theorem enlargement_with_passages {S : Set α} {R K : ℝ} (hR : 0 < R) (hK : 1 ≤ K)
    (T A : Finset α)
    (hsep : (↑T : Set α).Pairwise fun x y => (2 / 3) * R < dist x y)
    (hnear : ∀ z ∈ T, ∃ a ∈ A, dist a z ≤ K * R)
    (P : ∀ z : T, LocalPassage S z (R / 8))
    (hne : (coverCosts S (R / 16)).Nonempty) :
    (R / 8) * T.card ≤ coverPrice S (R / 16) - coverPrice S ((2 * K + 1) * R) +
      (2 * K + 1) * R * A.card := by
  classical
  let b := (2 * K + 1) * R
  let r := (K + 1 / 2) * R
  have hr : 0 ≤ r := mul_nonneg (by linarith) hR.le
  have hrb : 2 * r = b := by dsimp [r, b]; ring
  have hsb : R / 16 ≤ b := by dsimp [b]; nlinarith
  have hd := coverPrice_passage_packets T A Subtype.val (fun _ => R / 8) P hr hsb hrb.le
    (by
      intro x y hxy t ht u hu
      have hfar := hsep x.2 y.2 (fun he => hxy (Subtype.ext he))
      have h₀ := (P x).close t ht
      have h₁ := (P y).close u hu
      have h₂ := dist_triangle4 (↑x : α) ((P x).path t) ((P y).path u) (↑y : α)
      rw [dist_comm ((P y).path u) (↑y : α)] at h₂
      linarith)
    (by
      intro z
      obtain ⟨a, ha, hza⟩ := hnear z z.2
      refine ⟨a, ha, fun t ht => ?_⟩
      have h₀ := (P z).close t ht
      have h₁ := dist_triangle a (↑z : α) ((P z).path t)
      change _ ≤ (K + 1 / 2) * R
      linarith)
    hne
  rw [hrb] at hd
  change _ ≤ coverPrice S (R / 16) - coverPrice S b + b * A.card
  calc
    (R / 8) * T.card = ∑ _ ∈ T.attach, R / 8 := by simp [mul_comm]
    _ ≤ _ := (Finset.sum_le_sum fun i _ => (P i).span).trans hd

theorem enlargement_drop {γ : ℝ → α} (hγ : Continuous γ) {L R K : ℝ}
    (hR : 0 < R) (hK : 1 ≤ K) (T A : Finset α)
    (hT : ∀ z ∈ T, z ∈ γ '' Icc 0 L)
    (hsep : (↑T : Set α).Pairwise fun x y => (2 / 3) * R < dist x y)
    (hnear : ∀ z ∈ T, ∃ a ∈ A, dist a z ≤ K * R)
    (hne : (coverCosts (γ '' Icc 0 L) (R / 16)).Nonempty) :
    let F := coverPrice (γ '' Icc 0 L)
    (R / 8) * T.card ≤ F (R / 16) - F ((2 * K + 1) * R) + (2 * K + 1) * R * A.card := by
  classical
  dsimp only
  by_cases ht : 1 < T.card
  · obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp ht
    have hP (z : T) : Nonempty (LocalPassage (γ '' Icc 0 L) z (R / 8)) := by
      obtain ⟨w, hw, hzw⟩ : ∃ w ∈ T, ↑z ≠ w := by
        by_cases he : (↑z : α) = x
        · exact ⟨y, hy, he ▸ hxy⟩
        · exact ⟨x, hx, he⟩
      have hfar := hsep z.2 hw hzw
      obtain ⟨a, ha, he⟩ := hT z z.2
      obtain ⟨b, hb, rfl⟩ := hT w hw
      rw [← he]
      exact exists_localPassage γ hγ (by positivity) ha hb (by rw [he]; linarith)
    exact enlargement_with_passages hR hK T A hsep hnear
      (fun z => Classical.choice (hP z)) hne
  · have hb : 0 ≤ (2 * K + 1) * R := mul_nonneg (by linarith) hR.le
    have hmono := coverPrice_antitone (show R / 16 ≤ (2 * K + 1) * R by nlinarith) hne
    rcases T.eq_empty_or_nonempty with h | h
    · simp only [h, Finset.card_empty, Nat.cast_zero, mul_zero]
      nlinarith [mul_nonneg hb (Nat.cast_nonneg (α := ℝ) A.card)]
    · obtain ⟨z, hz⟩ := h
      obtain ⟨a, ha, _⟩ := hnear z hz
      have hAc : (1 : ℝ) ≤ A.card := by exact_mod_cast Finset.card_pos.mpr ⟨a, ha⟩
      have hTc : (T.card : ℝ) ≤ 1 := by exact_mod_cast (le_of_not_gt ht)
      nlinarith [mul_le_mul_of_nonneg_left hTc (show 0 ≤ R / 8 by positivity),
        mul_le_mul_of_nonneg_left hAc hb]

theorem enlargement {γ : ℝ → α} (hγ : Continuous γ) {L K : ℝ} (hL : 0 ≤ L) (hK : 1 ≤ K)
    (hLipschitz : ∀ a ∈ Icc (0 : ℝ) L, ∀ b ∈ Icc (0 : ℝ) L, dist (γ a) (γ b) ≤ |a - b|)
    (J : Finset ℤ) (A T : ℤ → Finset α)
    (hT : ∀ j ∈ J, ∀ z ∈ T j, z ∈ γ '' Icc 0 L)
    (hsep : ∀ j ∈ J, (↑(T j) : Set α).Pairwise fun x y => (2 / 3) * scale j < dist x y)
    (hnear : ∀ j ∈ J, ∀ z ∈ T j, ∃ a ∈ A j, dist a z ≤ K * scale j)
    (k : ℕ) (hk : 2 * K + 1 ≤ (1 / 16) * scale k) :
    ∑ j ∈ J, scale j * (T j).card ≤
      8 * ((k : ℝ) * L + (2 * K + 1) * ∑ j ∈ J, scale j * (A j).card) := by
  let F := coverPrice (γ '' Icc 0 L)
  obtain ⟨hne, hbdd, hm⟩ := walk_coverPrices γ hL hLipschitz
  have hdrop := sum_rescaled_price_drops F (fun s hs => (hbdd s hs).1)
    (fun s hs => (hbdd s hs).2) hm (by norm_num : 0 < (1 / 16 : ℝ))
    (show 0 < 2 * K + 1 by linarith) J k hk
  have hsum : ∑ j ∈ J, ((scale j / 8) * (T j).card) ≤
      ∑ j ∈ J, ((F ((1 / 16) * scale j) - F ((2 * K + 1) * scale j)) +
        (2 * K + 1) * scale j * (A j).card) := by
    refine Finset.sum_le_sum fun j hj => ?_
    have hdiv : scale j / 16 = (1 / 16) * scale j := by ring
    simpa only [F, hdiv] using enlargement_drop hγ (scale_pos j) hK (T j) (A j)
      (hT j hj) (hsep j hj) (hnear j hj) (hne _ (by positivity [scale_pos j]))
  simp_rw [Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum] at hsum
  have hmul : ∑ j ∈ J, ((scale j / 8) * (T j).card) =
      (1 / 8) * ∑ j ∈ J, scale j * (T j).card := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hmul] at hsum
  linarith

end DeterministicInsertion
