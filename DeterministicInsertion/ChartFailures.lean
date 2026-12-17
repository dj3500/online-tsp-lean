module

public import DeterministicInsertion.Enlargement

/-! The diameter-cover saving when a site has small passage defects but no chart. -/

@[expose] public section

open Set
open scoped BigOperators

namespace DeterministicInsertion

variable {α : Type*} [PseudoMetricSpace α]

def tourBall (γ : ℝ → α) (L : ℝ) (p : α) (R : ℝ) : Set α :=
  (γ '' Icc 0 L) ∩ Metric.closedBall p R

def BallDefectBound (γ : ℝ → α) (L : ℝ) (p : α) (R δ : ℝ) : Prop :=
  ∀ a b, 0 ≤ a → b ≤ L → a ≤ b →
    (∀ t ∈ Icc a b, dist p (γ t) ≤ R) → DefectOn γ a b δ

theorem ChartOn.weaken {f : α → ℝ} {S : Set α} {e e' : ℝ} (h : ChartOn f S e) (he : e ≤ e') :
    ChartOn f S e' := by
  intro x hx y hy
  exact (h hx hy).trans he

private theorem distance_coordinate_lipschitz (a x y : α) :
    dist (dist a x) (dist a y) ≤ dist x y := by
  rw [Real.dist_eq, dist_comm a x, dist_comm a y]
  exact abs_dist_sub_le x y a

theorem DefectOn.distance_chart {γ : ℝ → α} {a b δ : ℝ} (hd : DefectOn γ a b δ) :
    ChartOn (dist (γ a)) (γ '' Icc a b) δ := by
  rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
  apply abs_le.mpr
  have hl := distance_coordinate_lipschitz (γ a) (γ u) (γ v)
  rw [Real.dist_eq] at hl
  rcases le_total u v with h | h
  · have hδ := hd le_rfl hu.1 h hv.2
    unfold defect at hδ
    constructor <;> linarith [neg_abs_le (dist (γ a) (γ u) - dist (γ a) (γ v))]
  · have hδ := hd le_rfl hv.1 h hu.2
    unfold defect at hδ
    rw [dist_comm (γ v) (γ u)] at hδ
    constructor <;> linarith [le_abs_self (dist (γ a) (γ u) - dist (γ a) (γ v))]

theorem DefectOn.chart_of_near_passage {γ : ℝ → α} {a b δ r : ℝ} (hd : DefectOn γ a b δ)
    {S : Set α} (hnear : ∀ x ∈ S, ∃ t ∈ Icc a b, dist x (γ t) ≤ r) :
    ChartOn (dist (γ a)) S (δ + 4 * r) := by
  intro x hx y hy
  obtain ⟨u, hu, hxu⟩ := hnear x hx
  obtain ⟨v, hv, hyv⟩ := hnear y hy
  let f := dist (γ a)
  have h₀ := abs_le.mp (hd.distance_chart ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩)
  change -δ ≤ dist (γ u) (γ v) - |f (γ u) - f (γ v)| ∧
      dist (γ u) (γ v) - |f (γ u) - f (γ v)| ≤ δ at h₀
  have h₁ := dist_triangle4 x (γ u) (γ v) y
  have h₂ := dist_triangle4 (γ u) x y (γ v)
  rw [dist_comm (γ v) y] at h₁
  rw [dist_comm (γ u) x] at h₂
  have h₃ := dist_triangle4 (f x) (f (γ u)) (f (γ v)) (f y)
  have h₄ := dist_triangle4 (f (γ u)) (f x) (f y) (f (γ v))
  rw [dist_comm (f (γ v)) (f y)] at h₃
  rw [dist_comm (f (γ u)) (f x)] at h₄
  have h₅ := distance_coordinate_lipschitz (γ a) x (γ u)
  have h₆ := distance_coordinate_lipschitz (γ a) y (γ v)
  change dist (f x) (f (γ u)) ≤ _ at h₅
  change dist (f y) (f (γ v)) ≤ _ at h₆
  simp only [Real.dist_eq] at h₃ h₄ h₅ h₆
  change abs (dist x y - |f x - f y|) ≤ _
  exact abs_le.mpr ⟨by linarith [h₀.1], by linarith [h₀.2]⟩

structure ChartGap (S : Set α) (p : α) (R e : ℝ) where
  first : LocalPassage S p (512 * R)
  first_span : 1024 * R - e / 100 ≤ dist (first.path first.left) (first.path first.right)
  missed : α
  missed_near : dist p missed ≤ 256 * R
  away : ∀ t ∈ Icc first.left first.right, e / 5 < dist missed (first.path t)
  second : LocalPassage S missed (e / 8)

theorem exists_chartGap {γ : ℝ → α} (hγ : Continuous γ) {L R e : ℝ} {p : α} (he₀ : 0 < e) (heR : e ≤ R)
    (hp : p ∈ γ '' Icc 0 L) (hstart : 1024 * R < dist p (γ 0))
    (hend : 1024 * R < dist p (γ L)) (hd : BallDefectBound γ L p (1024 * R) (e / 100))
    (hno : ¬ ∃ f, ChartOn f (tourBall γ L p (256 * R)) e) :
    Nonempty (ChartGap (γ '' Icc 0 L) p R e) := by
  obtain ⟨m, hm, he⟩ := hp
  have hz : dist p (γ m) = 0 := by rw [he, dist_self]
  obtain ⟨a, b, ha, ham, hmb, hb, hpass⟩ :=
    exists_ballPassage hγ (p := p) (R := 512 * R) hm.1 hm.2
      (by linarith) (by linarith) (by linarith)
  have hdef := hd a b ha hb hpass.ordered fun t ht => (hpass.inside ht).trans (by linarith)
  have hspan : 1024 * R - e / 100 ≤ dist (γ a) (γ b) := by
    have h₀ := hdef le_rfl ham hmb le_rfl
    unfold defect at h₀
    rw [he, dist_comm (γ a) p, hpass.left_eq, hpass.right_eq] at h₀
    linarith
  let P : LocalPassage (γ '' Icc 0 L) p (512 * R) :=
    ⟨γ, a, b, hpass.ordered, hγ.continuousOn,
      fun t ht => ⟨t, ⟨ha.trans ht.1, ht.2.trans hb⟩, rfl⟩,
      fun _ ht => hpass.inside ht, (show 512 * R ≤ 1024 * R - e / 100 by linarith).trans hspan⟩
  obtain ⟨q, hq, hfar⟩ :
      ∃ q ∈ tourBall γ L p (256 * R), ∀ t ∈ Icc a b, e / 5 < dist q (γ t) := by
    by_contra! h
    exact hno ⟨_, (hdef.chart_of_near_passage h).weaken (by linarith)⟩
  obtain ⟨u, hu, hqu⟩ := hq.1
  have hqnear : dist p q ≤ 256 * R := by
    have h := hq.2
    change dist q p ≤ 256 * R at h
    rwa [dist_comm] at h
  have hqm : e / 8 ≤ dist (γ u) (γ m) := by
    rw [hqu]
    linarith [hfar m ⟨ham, hmb⟩]
  obtain ⟨Q⟩ := exists_localPassage γ hγ (div_pos he₀ (by norm_num)) hu hm hqm
  exact ⟨⟨P, hspan, q, hqnear, hfar, hqu ▸ Q⟩⟩

theorem chart_failure_drop_at {γ : ℝ → α} (hγ : Continuous γ) {L R e : ℝ}
    (he₀ : 0 < e) (heR : e ≤ R)
    (Z : Finset α) (hsep : (↑Z : Set α).Pairwise fun x y => 4096 * R < dist x y)
    (hZ : ∀ z ∈ Z, z ∈ γ '' Icc 0 L)
    (hstart : ∀ z ∈ Z, 1024 * R < dist z (γ 0))
    (hend : ∀ z ∈ Z, 1024 * R < dist z (γ L))
    (hd : ∀ z ∈ Z, BallDefectBound γ L z (1024 * R) (e / 100))
    (hno : ∀ z ∈ Z, ¬ ∃ f, ChartOn f (tourBall γ L z (256 * R)) e)
    (hne : (coverCosts (γ '' Icc 0 L) (e / 10000)).Nonempty) :
    let F := coverPrice (γ '' Icc 0 L)
    (e / 10) * Z.card ≤ F (e / 10000) - F (4096 * R) := by
  classical
  dsimp only
  let G := fun z : Z => Classical.choice
    (exists_chartGap hγ he₀ heR (hZ z z.2) (hstart z z.2) (hend z z.2) (hd z z.2) (hno z z.2))
  let root : Z ⊕ Z → Z := Sum.elim id id
  let center : Z ⊕ Z → α := Sum.elim Subtype.val (fun z => (G z).missed)
  let radius : Z ⊕ Z → ℝ := Sum.elim (fun _ => 512 * R) (fun _ => e / 8)
  let P : ∀ i, LocalPassage (γ '' Icc 0 L) (center i) (radius i)
    | .inl z => (G z).first
    | .inr z => (G z).second
  let I : Finset (Z ⊕ Z) := Finset.univ
  let s := e / 10000
  have hR : 0 < R := he₀.trans_le heR
  have hs : 0 ≤ s := (div_pos he₀ (by norm_num)).le
  have hclose (i : Z ⊕ Z) (t : ℝ) (ht : t ∈ Icc (P i).left (P i).right) :
      dist (↑(root i) : α) ((P i).path t) ≤ 512 * R := by
    cases i with
    | inl z => exact (G z).first.close t ht
    | inr z =>
      have h₀ := (G z).missed_near
      have h₁ := (G z).second.close t ht
      have h₂ := dist_triangle (↑z : α) (G z).missed ((G z).second.path t)
      change dist (↑z : α) ((G z).second.path t) ≤ _
      linarith
  have hacross (z : Z)
      (t : ℝ) (ht : t ∈ Icc (G z).first.left (G z).first.right)
      (u : ℝ) (hu : u ∈ Icc (G z).second.left (G z).second.right) :
      s < dist ((G z).first.path t) ((G z).second.path u) := by
    have h₀ := dist_triangle (G z).missed ((G z).second.path u) ((G z).first.path t)
    rw [dist_comm ((G z).second.path u) ((G z).first.path t)] at h₀
    dsimp [s]
    linarith [(G z).away t ht, (G z).second.close u hu]
  have hdis (i j : I) (hij : i ≠ j) (t : ℝ) (ht : t ∈ Icc (P i).left (P i).right)
      (u : ℝ) (hu : u ∈ Icc (P j).left (P j).right) :
      s < dist ((P i).path t) ((P j).path u) := by
    by_cases h : root i = root j
    · obtain ⟨i, hi⟩ := i
      obtain ⟨j, hj⟩ := j
      cases i with
      | inl x =>
        cases j with
        | inl y => exact (hij (Subtype.ext (congrArg Sum.inl h))).elim
        | inr y =>
          change x = y at h
          subst y
          exact hacross x t ht u hu
      | inr x =>
        cases j with
        | inl y =>
          change x = y at h
          subst y
          rw [dist_comm]
          exact hacross x u hu t ht
        | inr y => exact (hij (Subtype.ext (congrArg Sum.inr h))).elim
    · have hfar := hsep (root i).2 (root j).2 (fun h' => h (Subtype.ext h'))
      have h₀ := dist_triangle4 (↑(root i) : α) ((P i).path t) ((P j).path u) (↑(root j) : α)
      rw [dist_comm ((P j).path u) (↑(root j) : α)] at h₀
      dsimp [s]
      linarith [hclose i t ht, hclose j u hu]
  have hpay := coverPrice_passage_packets I Z (fun i => (P i).path) (fun i => (P i).left)
    (fun i => (P i).right) (fun i => (P i).ordered) (fun i => (P i).cont) (fun i => (P i).mem)
    (r := 512 * R + s) (b := 4096 * R)
    (by positivity) (by dsimp [s]; linarith) (by dsimp [s]; linarith)
    hdis (fun i => ⟨root i, (root i).2, fun t ht => add_le_add (hclose i t ht) (le_refl s)⟩) hne
  have hspan : (1024 * R - e / 100 + e / 8) * Z.card ≤
      ∑ i ∈ I.attach, dist ((P i).path (P i).left) ((P i).path (P i).right) := by
    rw [Finset.sum_attach (s := I) (f := fun i => dist ((P i).path (P i).left) ((P i).path (P i).right))]
    change _ ≤ ∑ i : Z ⊕ Z, dist ((P i).path (P i).left) ((P i).path (P i).right)
    rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    calc
      _ = ∑ _ : Z, (1024 * R - e / 100 + e / 8) := by simp [mul_comm]; ring
      _ ≤ _ := Finset.sum_le_sum fun z _ => add_le_add (G z).first_span (G z).second.span
  have hsave : e / 10 ≤ 1024 * R - e / 100 + e / 8 - 2 * (512 * R + s) := by
    dsimp [s]
    linarith
  have hmul := mul_le_mul_of_nonneg_right hsave (Nat.cast_nonneg (α := ℝ) Z.card)
  change _ ≤ coverPrice (γ '' Icc 0 L) s - coverPrice (γ '' Icc 0 L) (4096 * R)
  linarith only [hspan, hpay, hmul, sub_mul (1024 * R - e / 100 + e / 8)
    (2 * (512 * R + s)) (Z.card : ℝ)]

theorem chart_failure_drop {γ : ℝ → α} (hγ : Continuous γ) {L R : ℝ} (hR : 0 < R)
    (Z : Finset α) (hsep : (↑Z : Set α).Pairwise fun x y => 4096 * R < dist x y)
    (hZ : ∀ z ∈ Z, z ∈ γ '' Icc 0 L)
    (hstart : ∀ z ∈ Z, 1024 * R < dist z (γ 0))
    (hend : ∀ z ∈ Z, 1024 * R < dist z (γ L))
    (hd : ∀ z ∈ Z, BallDefectBound γ L z (1024 * R) (ε * R / 100))
    (hno : ∀ z ∈ Z, ¬ ∃ f, ChartOn f (tourBall γ L z (256 * R)) (ε * R))
    (hne : (coverCosts (γ '' Icc 0 L) (ε * R / 10000)).Nonempty) :
    (ε * R / 10) * Z.card ≤ coverPrice (γ '' Icc 0 L) (ε * R / 10000) -
      coverPrice (γ '' Icc 0 L) (4096 * R) := by
  have hε : ε ≤ 1 := by norm_num [ε]
  exact chart_failure_drop_at hγ (mul_pos ε_pos hR)
    ((mul_le_mul_of_nonneg_right hε hR.le).trans_eq (one_mul _))
    Z hsep hZ hstart hend hd hno hne

theorem near_start_weight {o : α} {L : ℝ} (hL : 0 ≤ L)
    (J : Finset ℤ) (Z : ℤ → Finset α) (hJ : ∀ j ∈ J, scale j ≤ L)
    (hsep : ∀ j ∈ J, (↑(Z j) : Set α).Pairwise fun x y => 4096 * scale j < dist x y)
    (hnear : ∀ j ∈ J, ∀ z ∈ Z j, dist z o ≤ 1024 * scale j) :
    ∑ j ∈ J, scale j * (Z j).card ≤ 3 * L := by
  refine (Finset.sum_le_sum (g := scale) ?_).trans (sum_scale_bounded J hL hJ)
  intro j hj
  have hcard : (Z j).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro x hx y hy
    by_contra! hne
    have h₀ := hsep j hj hx hy hne
    have h₁ := dist_triangle x o y
    rw [dist_comm o y] at h₁
    linarith [hnear j hj x hx, hnear j hj y hy, scale_pos j]
  exact (mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) (scale_pos j).le).trans_eq (mul_one _)

theorem chart_failure_weight {γ : ℝ → α} (hγ : Continuous γ) {L : ℝ} (hL : 0 ≤ L)
    (hclose : γ 0 = γ L)
    (hLipschitz : ∀ a ∈ Icc (0 : ℝ) L, ∀ b ∈ Icc (0 : ℝ) L, dist (γ a) (γ b) ≤ |a - b|)
    (J : Finset ℤ) (Z : ℤ → Finset α)
    (hsep : ∀ j ∈ J, (↑(Z j) : Set α).Pairwise fun x y => 4096 * scale j < dist x y)
    (hZ : ∀ j ∈ J, ∀ z ∈ Z j, z ∈ γ '' Icc 0 L)
    (hstart : ∀ j ∈ J, ∀ z ∈ Z j, 1024 * scale j < dist z (γ 0))
    (hd : ∀ j ∈ J, ∀ z ∈ Z j, BallDefectBound γ L z (1024 * scale j) (ε * scale j / 100))
    (hno : ∀ j ∈ J, ∀ z ∈ Z j, ¬ ∃ f, ChartOn f (tourBall γ L z (256 * scale j)) (ε * scale j)) :
    ∑ j ∈ J, scale j * (Z j).card ≤ (900 / ε) * L := by
  let F := coverPrice (γ '' Icc 0 L)
  obtain ⟨hne, hbdd, hm⟩ := walk_coverPrices γ hL hLipschitz
  have hc : 0 < ε / 10000 := div_pos ε_pos (by norm_num)
  have hk : (4096 : ℝ) ≤ (ε / 10000) * scale 90 := by norm_num [ε, scale]
  have ht := sum_rescaled_price_drops F (fun s hs => (hbdd s hs).1) (fun s hs => (hbdd s hs).2)
    hm hc (by norm_num : (0 : ℝ) < 4096) J 90 hk
  have hs : ∑ j ∈ J, (ε / 10) * (scale j * (Z j).card) ≤
      ∑ j ∈ J, (F ((ε / 10000) * scale j) - F (4096 * scale j)) := by
    refine Finset.sum_le_sum fun j hj => ?_
    have hh := chart_failure_drop hγ (scale_pos j) (Z j) (hsep j hj) (hZ j hj)
      (hstart j hj) (by rw [← hclose]; exact hstart j hj) (hd j hj) (hno j hj)
      (hne _ (div_pos (mul_pos ε_pos (scale_pos j)) (by norm_num)))
    rw [show ε / 10 * (scale j * (Z j).card) = ε * scale j / 10 * (Z j).card by ring,
      show ε / 10000 * scale j = ε * scale j / 10000 by ring]
    exact hh
  rw [← Finset.mul_sum] at hs
  have h₀ := hs.trans ht
  norm_num [ε] at h₀ ⊢
  linarith

end DeterministicInsertion
