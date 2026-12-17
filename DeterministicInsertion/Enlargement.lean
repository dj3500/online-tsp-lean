module

public import DeterministicInsertion.Covers

/-! Packing near anchors (Lemma `lem:enlargement` of the paper, `enlargement` here), with the
passage and cover-replacement estimates that it uses (Lemmas `lem:passages` and `lem:replacement`
of the paper). Lemma `lem:replacement` (Replacing paths by balls) is `path_replacement`, for
arbitrary continuous paths in the image of a curve, and `coverPrice_passage_packets` is its
covering argument for paths in a set with finite covers. -/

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

/-- The covering argument of Lemma `lem:replacement` (Replacing paths by balls), for finitely many
continuous paths `path i` on intervals `[left i, right i]` in a set `S` that has a finite cover by
sets of diameter at most `s`. Let `s ≤ b` and `r ≥ 0` with `2r ≤ b`, let points of different paths
be more than `s` apart, and let every path lie within distance `r - s` of some point of the finite
set `A`. Then `∑_i d(path i (left i), path i (right i)) ≤ H_s(S) - H_b(S) + 2r|A|`.
`path_replacement` is the statement of the paper, for the image of a curve. -/
theorem coverPrice_passage_packets {ι : Type*} {S : Set α} {s r b : ℝ}
    (I : Finset ι) (A : Finset α) (path : I → ℝ → α) (left right : I → ℝ)
    (hord : ∀ i, left i ≤ right i) (hcont : ∀ i, ContinuousOn (path i) (Icc (left i) (right i)))
    (hmem : ∀ i, ∀ t ∈ Icc (left i) (right i), path i t ∈ S)
    (hr : 0 ≤ r) (hs : s ≤ b) (hb : 2 * r ≤ b)
    (hsep : ∀ i j : I, i ≠ j → ∀ t ∈ Icc (left i) (right i),
      ∀ u ∈ Icc (left j) (right j), s < dist (path i t) (path j u))
    (hnear : ∀ i : I, ∃ a ∈ A, ∀ t ∈ Icc (left i) (right i), dist a (path i t) + s ≤ r)
    (hne : (coverCosts S s).Nonempty) :
    ∑ i ∈ I.attach, dist (path i (left i)) (path i (right i)) ≤
      coverPrice S s - coverPrice S b + 2 * r * A.card := by
  classical
  have hle : coverPrice S b +
      (∑ i ∈ I.attach, dist (path i (left i)) (path i (right i))) -
      2 * r * A.card ≤ coverPrice S s := by
    refine le_csInf hne ?_
    rintro w ⟨C, hC, rfl⟩
    let used := fun i : I => C.filter (fun c =>
      ∃ t ∈ Icc (left i) (right i), path i t ∈ c.points)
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
    have hcost : ∑ i ∈ I.attach, dist (path i (left i)) (path i (right i)) ≤
        ∑ c ∈ U, c.cost := by
      rw [Finset.sum_biUnion hrooms]
      refine Finset.sum_le_sum fun i _ => cover_passage_cost (s := s) (hord i) (hcont i) ?_
      constructor
      · rintro p ⟨t, ht, rfl⟩
        obtain ⟨c, hc, htc⟩ := hC.1 _ (hmem i t ht)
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
      have h₂ := dist_triangle a (path i t) x
      rw [dist_comm a x] at h₂
      change dist x a ≤ r
      linarith [hai t ht]
    have hprice := coverPrice_le_replacing hC hU A id hr hs hb hreplace
    linarith
  linarith

/-- **Lemma `lem:replacement` (Replacing paths by balls)**, as stated in the paper. Let `Γ` be the
image of a `1`-Lipschitz curve `γ` on `[0, L]` (such as the tour curve), let `0 < s ≤ b` and
`r ≥ 0` with `2r ≤ b`, and let `ψ_i` (`i ∈ ι`, a finite type) be continuous paths in `Γ`,
parametrized by `[0, 1]`, such that points of different paths are more than `s` apart. Let `A` be
a finite set such that each path `ψ_i` lies within distance `r - s` of some point of `A`. Then
`∑_i d(ψ_i(0), ψ_i(1)) ≤ H_s(Γ) - H_b(Γ) + 2r|A|`, where `H_s` is `coverPrice`. -/
theorem path_replacement {ι : Type*} [Fintype ι] {γ : ℝ → α} {L s r b : ℝ} (hL : 0 ≤ L)
    (hγ : ∀ t ∈ Icc (0 : ℝ) L, ∀ u ∈ Icc (0 : ℝ) L, dist (γ t) (γ u) ≤ |t - u|)
    (hs : 0 < s) (hsb : s ≤ b) (hr : 0 ≤ r) (hb : 2 * r ≤ b) (A : Finset α) (ψ : ι → ℝ → α)
    (hc : ∀ i, ContinuousOn (ψ i) (Icc 0 1)) (hin : ∀ i, ψ i '' Icc 0 1 ⊆ γ '' Icc 0 L)
    (hsep : ∀ i j, i ≠ j → ∀ x ∈ ψ i '' Icc 0 1, ∀ y ∈ ψ j '' Icc 0 1, s < dist x y)
    (hnear : ∀ i, ∃ a ∈ A, ∀ x ∈ ψ i '' Icc 0 1, dist a x ≤ r - s) :
    ∑ i, dist (ψ i 0) (ψ i 1) ≤
      coverPrice (γ '' Icc 0 L) s - coverPrice (γ '' Icc 0 L) b + 2 * r * A.card := by
  have h := coverPrice_passage_packets Finset.univ A (fun i => ψ i.1) (fun _ => 0) (fun _ => 1)
    (fun _ => zero_le_one) (fun i => hc i.1) (fun i t ht => hin i.1 (mem_image_of_mem _ ht))
    hr hsb hb
    (fun i j hij t ht u hu => hsep i.1 j.1 (fun he => hij (Subtype.ext he)) _
      (mem_image_of_mem _ ht) _ (mem_image_of_mem _ hu))
    (fun i => by
      obtain ⟨a, ha, hai⟩ := hnear i.1
      exact ⟨a, ha, fun t ht => le_sub_iff_add_le.mp (hai _ (mem_image_of_mem _ ht))⟩)
    ((walk_coverPrices γ hL hγ).1 s hs)
  rwa [Finset.sum_attach Finset.univ fun i => dist (ψ i 0) (ψ i 1)] at h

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
  have hd := coverPrice_passage_packets T A (fun z => (P z).path) (fun z => (P z).left)
    (fun z => (P z).right) (fun z => (P z).ordered) (fun z => (P z).cont) (fun z => (P z).mem)
    hr hsb hrb.le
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
