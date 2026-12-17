module

public import DeterministicInsertion.Extensions.Precision
public import DeterministicInsertion.Extensions.FiniteSample
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-! The David--Schul necessary estimate, with no doubling or nesting hypothesis. -/

@[expose] public section

open Set MeasureTheory
open scoped BigOperators Classical

namespace DeterministicInsertion.Extension

variable {Y : Type*} [MetricSpace Y]

noncomputable def minDefect (x y z : Y) : ℝ :=
  min (defect x y z) (min (defect y z x) (defect z x y))

theorem minDefect_nonneg (x y z : Y) : 0 ≤ minDefect x y z :=
  le_min (defect_nonneg ..) (le_min (defect_nonneg ..) (defect_nonneg ..))

theorem minDefect_rotate (x y z : Y) : minDefect y z x = minDefect x y z := by
  unfold minDefect
  ac_rfl

theorem minDefect_reverse (x y z : Y) : minDefect z y x = minDefect x y z := by
  unfold minDefect
  rw [defect_reverse x y z, defect_reverse y z x, defect_reverse z x y]
  ac_rfl

theorem minDefect_le_dist (x y z : Y) : minDefect x y z ≤ dist x y := by
  rcases le_total (dist y z) (dist x z) with h | h
  · exact (min_le_left _ _).trans (by unfold defect; linarith)
  · refine (min_le_right _ _).trans ((min_le_right _ _).trans ?_)
    unfold defect
    rw [dist_comm z x, dist_comm z y]
    linarith

private theorem chart_defect_le {f : Y → ℝ} {S : Set Y} {e : ℝ}
    (hf : ChartOn f S e) {x y z : Y} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
    (hxy : f x ≤ f y) (hyz : f y ≤ f z) : defect x y z ≤ 3 * e := by
  have ha := (hf.bounds hx hy).2
  have hb := (hf.bounds hy hz).2
  have hc := (hf.bounds hx hz).1
  rw [abs_of_nonpos (sub_nonpos.mpr hxy)] at ha
  rw [abs_of_nonpos (sub_nonpos.mpr hyz)] at hb
  rw [abs_of_nonpos (sub_nonpos.mpr (hxy.trans hyz))] at hc
  unfold defect
  linarith

theorem ChartOn.minDefect_le {f : Y → ℝ} {S : Set Y} {e : ℝ}
    (hf : ChartOn f S e) {x y z : Y} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) :
    minDefect x y z ≤ 3 * e := by
  have H (a b c : Y) (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
      (hab : f a ≤ f b) (hbc : f b ≤ f c) : minDefect a b c ≤ 3 * e :=
    (min_le_left _ _).trans (chart_defect_le hf ha hb hc hab hbc)
  rcases le_total (f x) (f y) with hxy | hyx
  · rcases le_total (f y) (f z) with hyz | hzy
    · exact H x y z hx hy hz hxy hyz
    · rcases le_total (f x) (f z) with hxz | hzx
      · rw [← minDefect_rotate x y z, ← minDefect_reverse y z x]
        exact H x z y hx hz hy hxz hzy
      · rw [← minDefect_rotate x y z, ← minDefect_rotate y z x]
        exact H z x y hz hx hy hzx hxy
  · rcases le_total (f x) (f z) with hxz | hzx
    · rw [← minDefect_rotate x y z, ← minDefect_rotate y z x, ← minDefect_reverse z x y]
      exact H y x z hy hx hz hyx hxz
    · rcases le_total (f y) (f z) with hyz | hzy
      · rw [← minDefect_rotate x y z]
        exact H y z x hy hz hx hyz hzx
      · rw [← minDefect_reverse x y z]
        exact H z y x hz hy hx hzy hyx

def ballDefects (z : Y) (s : ℝ) : Set ℝ :=
  {d | ∃ x ∈ Metric.closedBall z s, ∃ y ∈ Metric.closedBall z s,
    ∃ w ∈ Metric.closedBall z s, d = minDefect x y w}

noncomputable def betaSquared (z : Y) (s : ℝ) : ℝ := sSup (ballDefects z s) / s

private theorem ballDefects_nonempty {z : Y} {s : ℝ} (hs : 0 ≤ s) : (ballDefects z s).Nonempty :=
  ⟨_, z, Metric.mem_closedBall_self hs, z, Metric.mem_closedBall_self hs,
    z, Metric.mem_closedBall_self hs, rfl⟩

private theorem ballDefects_upper (z : Y) (s : ℝ) : 2 * s ∈ upperBounds (ballDefects z s) := by
  rintro d ⟨x, hx, y, hy, w, hw, rfl⟩
  have ht := dist_triangle x z y
  rw [dist_comm z y] at ht
  exact (minDefect_le_dist x y w).trans (ht.trans (by
    change dist x z ≤ s at hx
    change dist y z ≤ s at hy
    linarith))

theorem betaSquared_bounds (z : Y) {s : ℝ} (hs : 0 < s) : 0 ≤ betaSquared z s ∧ betaSquared z s ≤ 2 := by
  constructor
  · refine div_nonneg ((minDefect_nonneg z z z).trans (le_csSup ⟨_, ballDefects_upper z s⟩ ?_)) hs.le
    exact ⟨z, Metric.mem_closedBall_self hs.le, z, Metric.mem_closedBall_self hs.le,
      z, Metric.mem_closedBall_self hs.le, rfl⟩
  · apply (div_le_iff₀ hs).mpr
    exact csSup_le (ballDefects_nonempty hs.le) (ballDefects_upper z s)

theorem betaSquared_witness {z : Y} {s b : ℝ} (hs : 0 < s) (h : b < betaSquared z s) :
    ∃ x ∈ Metric.closedBall z s, ∃ y ∈ Metric.closedBall z s,
      ∃ w ∈ Metric.closedBall z s, b * s < minDefect x y w := by
  obtain ⟨d, ⟨x, hx, y, hy, w, hw, rfl⟩, hd⟩ :=
    exists_lt_of_lt_csSup (ballDefects_nonempty hs.le) ((lt_div_iff₀ hs).mp h)
  exact ⟨x,hx,y,hy,w,hw,hd⟩

noncomputable def ballRadius (A : ℝ) (i : ℤ) : ℝ := A * (2 : ℝ) ^ (-i)

theorem ballRadius_pos {A : ℝ} (hA : 0 < A) (i : ℤ) : 0 < ballRadius A i :=
  mul_pos hA (zpow_pos (by norm_num) _)

private noncomputable def dyadicLevel (A : ℝ) (hA : 0 < A) (i : ℤ) : ℤ :=
  roundUp (ballRadius A i) (ballRadius_pos hA i)

private theorem dyadicLevel_bounds {A : ℝ} (hA : 0 < A) (i : ℤ) :
    ballRadius A i ≤ scale (dyadicLevel A hA i) ∧
      scale (dyadicLevel A hA i) < (3 / 2) * ballRadius A i := by
  obtain ⟨h₁, h₂⟩ := roundUp_spec (ballRadius A i) (ballRadius_pos hA i)
  change scale (dyadicLevel A hA i - 1) < ballRadius A i at h₁
  rw [scale_pred] at h₁
  exact ⟨h₂, by linarith⟩

private theorem dyadicLevel_injective {A : ℝ} (hA : 0 < A) :
    Function.Injective (dyadicLevel A hA) := by
  have h (i j : ℤ) (hij : i < j) : dyadicLevel A hA i ≠ dyadicLevel A hA j := by
    intro he
    have h₀ := dyadicLevel_bounds hA i
    have h₁ := dyadicLevel_bounds hA j
    rw [he] at h₀
    have h₂ : 2 * ballRadius A j ≤ ballRadius A i := by
      have h := (zpow_right_strictMono₀ (by norm_num : (1 : ℝ) < 2)).monotone
        (show -j + 1 ≤ -i by omega)
      rw [zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)] at h
      have hh := mul_le_mul_of_nonneg_left h hA.le
      unfold ballRadius
      linarith only [hh, show 2 * (A * (2 : ℝ) ^ (-j)) = A * ((2 : ℝ) ^ (-j) * 2) by ring]
    linarith [h₀.1, h₁.2, ballRadius_pos hA j]
  intro i j he
  rcases lt_trichotomy i j with hij | hij | hij
  · exact (h i j hij he).elim
  · exact hij
  · exact (h j i hij he.symm).elim

section Hausdorff

variable [MeasurableSpace Y] [BorelSpace Y]

/-- Lemma `lem:beta-level` (balls with large `β`-numbers), for a finite selection of
center/scale pairs. -/
theorem beta_level_weight (hY : IsPreconnected (univ : Set Y)) (hH : μH[1] (univ : Set Y) ≠ ⊤)
    {A : ℝ} (hA : 1 ≤ A) (X : ℤ → Set Y)
    (hsep : ∀ i, (X i).Pairwise fun z w => (2 : ℝ) ^ (-i) ≤ dist z w)
    (a m : ℕ) (ha : A ≤ scale a) (E : Finset (ℤ × Y))
    (hX : ∀ p ∈ E, p.2 ∈ X p.1)
    (hlarge : ∀ p ∈ E, (1 : ℝ) / 2 ^ m < betaSquared p.2 (ballRadius A p.1)) :
    ∑ p ∈ E, ballRadius A p.1 ≤
      8 * chartConstant a * ((m : ℝ) + 1) * 2 ^ m * (μH[1] (univ : Set Y)).toReal := by
  classical
  rcases E.eq_empty_or_nonempty with hE | hE
  · rw [hE, Finset.sum_empty]
    positivity [chartConstant_pos a]
  have hA₀ : 0 < A := zero_lt_one.trans_le hA
  let j := dyadicLevel A hA₀
  have hW (p : E) := betaSquared_witness (ballRadius_pos hA₀ p.1.1) (hlarge p p.2)
  choose x hx y hy w hw hbig using hW
  let V := fun p : E => ({p.1.2, x p, y p, w p} : Finset Y)
  let S := (Finset.univ : Finset E).biUnion V
  have hs (p : E) (q : Y) (hq : q ∈ V p) : q ∈ S := Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, hq⟩
  have hz (p : E) : p.1.2 ∈ S := hs p _ (by simp [V])
  have hsx (p : E) : x p ∈ S := hs p _ (by simp [V])
  have hsy (p : E) : y p ∈ S := hs p _ (by simp [V])
  have hsw (p : E) : w p ∈ S := hs p _ (by simp [V])
  obtain ⟨l, hnodup, hl, hlen⟩ := finite_sample_tour hY hH S
  cases l with
  | nil =>
    obtain ⟨p, hp⟩ := hE
    have h := hz ⟨p, hp⟩
    rw [← hl] at h
    simp at h
  | cons p l =>
    let P : OfflineTour S := ⟨p, l, fun q => (List.mem_toFinset.symm.trans (by rw [hl]))⟩
    let F := P.frame
    let center := fun p : E => distanceVertex S p.1.2
    let lev := fun p : E => j p.1.1
    let J := (Finset.univ : Finset E).image lev
    let T := fun k => ((Finset.univ : Finset E).filter fun p => lev p = k).image center
    have hin (p : E) {q : Y} (hq : q ∈ S) (hball : q ∈ Metric.closedBall p.1.2 (ballRadius A p.1.1)) :
        distanceVertex S q ∈ F.domain (center p) (lev p) := by
      refine F.in_domain (F.visited (P.mem_sites.mpr ⟨q,hq,rfl⟩)) ?_
      change dist (distanceVertex S p.1.2) (distanceVertex S q) ≤ _
      rw [distanceVertex_eq S (hz p), dist_comm]
      have hb : dist q p.1.2 ≤ ballRadius A p.1.1 := hball
      linarith [(dyadicLevel_bounds hA₀ p.1.1).1, scale_pos (lev p)]
    have hchart (p : E) : ChartFailure F m (lev p) (center p) := by
      rintro ⟨f, hf⟩
      have h := ChartOn.minDefect_le hf (hin p (hsx p) (hx p)) (hin p (hsy p) (hy p)) (hin p (hsw p) (hw p))
      unfold minDefect defect at h
      simp only [distanceVertex_eq S (hsx p), distanceVertex_eq S (hsy p), distanceVertex_eq S (hsw p)] at h
      change minDefect (x p) (y p) (w p) ≤ 3 * (precision m * scale (lev p)) at h
      have hR := (dyadicLevel_bounds hA₀ p.1.1).2
      have hm : 0 < ((1 : ℝ) / 2 ^ m) := by positivity
      have he : precision m = ε * (1 / 2 ^ m) := by unfold precision; ring
      have hs : (3 : ℝ) * (ε * ((3 / 2) * ballRadius A p.1.1)) ≤ ballRadius A p.1.1 := by
        have := ballRadius_pos hA₀ p.1.1
        norm_num [ε]
        linarith
      rw [he] at h
      have h' := mul_lt_mul_of_pos_left hR (show 0 < (3 : ℝ) * ε * (1 / 2 ^ m) by
        positivity [ε_pos])
      have h'' := mul_le_mul_of_nonneg_left hs hm.le
      nlinarith only [hbig p, h', h'', h]
    have hs' (k : ℤ) (_ : k ∈ J) : (↑(T k) : Set (S → ℝ)).Pairwise
        fun u v => (2 / 3) * scale (k - a) < dist u v := by
      intro u hu v hv hne
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hv
      have hq' := (Finset.mem_filter.mp hq).2
      have hr' := (Finset.mem_filter.mp hr).2
      have hi : q.1.1 = r.1.1 := dyadicLevel_injective hA₀ (hq'.trans hr'.symm)
      have hnr : q.1.2 ≠ r.1.2 := fun he => hne (congrArg (distanceVertex S) he)
      have hse := hsep q.1.1 (hX q q.2) (hi.symm ▸ hX r r.2) hnr
      change _ < dist (distanceVertex S q.1.2) (distanceVertex S r.1.2)
      rw [distanceVertex_eq S (hz q)]
      have h₀ : scale k < (3 / 2) * ballRadius A q.1.1 := by
        rw [← hq']; exact (dyadicLevel_bounds hA₀ q.1.1).2
      have hh : scale (k - a) * scale a = scale k := by rw [← scale_add, sub_add_cancel]
      have hmul := mul_le_mul_of_nonneg_left ha (scale_pos (k - a)).le
      have ht : (2 / 3) * scale (k - a) < (2 : ℝ) ^ (-q.1.1) := by
        apply (mul_lt_mul_iff_right₀ hA₀).mp
        unfold ballRadius at h₀
        nlinarith only [h₀, hh, hmul]
      exact ht.trans_le hse
    have hweight := chart_failure_weight_variable F m a J T
      (by intro k hk z hz'; obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp hz'
          exact P.mem_sites.mpr ⟨q.1.2, hz q, rfl⟩)
      hs' (by intro k hk z hz'; obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hz'
              simpa only [(Finset.mem_filter.mp hq).2] using hchart q)
    let dest : E → Σ _ : ℤ, (S → ℝ) := fun q => ⟨lev q, center q⟩
    have hd : Function.Injective dest := by
      intro q r he
      have hi : q.1.1 = r.1.1 := dyadicLevel_injective hA₀ (congrArg Sigma.fst he)
      have hj := congrArg (fun z : Σ _ : ℤ, (S → ℝ) => z.2) he
      change distanceVertex S q.1.2 = distanceVertex S r.1.2 at hj
      have h₀ := distanceVertex_eq S (b := r.1.2) (hz q)
      rw [hj, dist_self] at h₀
      exact Subtype.ext (Prod.ext hi (dist_eq_zero.mp h₀.symm))
    have hc : ∑ q ∈ E, ballRadius A q.1 ≤ ∑ k ∈ J, scale k * (T k).card := by
      rw [← Finset.sum_attach (s := E) (f := fun q => ballRadius A q.1)]
      calc
        _ ≤ ∑ d ∈ J.sigma T, scale d.1 := by
          refine Finset.sum_le_sum_of_injOn dest hd.injOn ?_
            (fun p _ => (dyadicLevel_bounds hA₀ p.1.1).1) (fun d _ _ => (scale_pos d.1).le)
          intro d hd
          obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hd
          exact Finset.mem_sigma.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),
            Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)⟩
        _ = _ := by simp [Finset.sum_sigma, mul_comm, nsmul_eq_mul]
    have hL : F.length ≤ 8 * (μH[1] (univ : Set Y)).toReal := hlen
    exact (hc.trans hweight).trans (by
      have hm := mul_le_mul_of_nonneg_left hL
        (show 0 ≤ chartConstant a * ((m : ℝ) + 1) * 2 ^ m by positivity [chartConstant_pos a])
      linarith only [hm, show chartConstant a * ((m : ℝ) + 1) * 2 ^ m *
        (8 * (μH[1] (univ : Set Y)).toReal) =
        8 * chartConstant a * ((m : ℝ) + 1) * 2 ^ m * (μH[1] (univ : Set Y)).toReal by ring])

private theorem exists_dyadicBand {b : ℝ} (hb : 0 < b) (h₂ : b ≤ 2) :
    ∃ m : ℕ, 1 / 2 ^ m < b ∧ b ≤ 2 / 2 ^ m := by
  obtain ⟨k, hk⟩ := exists_mem_Ioc_zpow hb (by norm_num : (1 : ℝ) < 2)
  have hk₀ : k ≤ 0 := by
    by_contra! h
    have h' := (zpow_right_strictMono₀ (by norm_num : (1 : ℝ) < 2)).monotone (show 1 ≤ k by omega)
    rw [zpow_one] at h'
    exact (not_lt_of_ge (h₂.trans h')) hk.1
  let m := (-k).toNat
  have he : k = -(m : ℤ) := by dsimp [m]; omega
  rw [he] at hk
  refine ⟨m, ?_, ?_⟩
  · simpa only [one_div, zpow_neg, zpow_natCast] using hk.1
  · simpa only [zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_neg, zpow_natCast, div_eq_mul_inv,
      mul_comm (2 : ℝ)] using hk.2

noncomputable def davidSchulConstant (a : ℕ) (p : ℝ) : ℝ :=
  8 * (2 : ℝ) ^ (p / 2) * chartConstant a / (1 - (2 : ℝ) ^ (1 - p / 2)) ^ (2 : ℕ)

private theorem ratio_bounds {p : ℝ} (hp : 2 < p) : 0 < (2 : ℝ) ^ (1 - p / 2) ∧ (2 : ℝ) ^ (1 - p / 2) < 1 := by
  refine ⟨Real.rpow_pos_of_pos (by norm_num) _, ?_⟩
  simpa only [Real.rpow_zero] using Real.rpow_lt_rpow_of_exponent_lt
    (by norm_num : (1 : ℝ) < 2) (show 1 - p / 2 < 0 by linarith)

theorem davidSchulConstant_pos (a : ℕ) {p : ℝ} (hp : 2 < p) : 0 < davidSchulConstant a p := by
  have h := (ratio_bounds hp).2
  unfold davidSchulConstant
  exact div_pos (by positivity [chartConstant_pos a]) (pow_pos (sub_pos.mpr h) _)

private theorem weighted_geometric {r : ℝ} (h₀ : 0 ≤ r) (hr : r < 1) :
    HasSum (fun m : ℕ => ((m : ℝ) + 1) * r ^ m) ((1 - r)⁻¹ ^ (2 : ℕ)) := by
  have hn : ‖r‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg h₀]
  have h := (hasSum_coe_mul_geometric_of_norm_lt_one hn).add (hasSum_geometric_of_norm_lt_one hn)
  have he : r / (1 - r) ^ 2 + (1 - r)⁻¹ = (1 - r)⁻¹ ^ (2 : ℕ) := by
    field_simp [ne_of_gt (sub_pos.mpr hr)]
    ring
  rw [he] at h
  have hef : (fun m : ℕ => ((m : ℝ) + 1) * r ^ m) =
      (fun m : ℕ => (m : ℝ) * r ^ m + r ^ m) := by funext m; ring
  rwa [hef]

private theorem band_power (p : ℝ) (m : ℕ) :
    (2 / (2 : ℝ) ^ m) ^ (p / 2) * (2 : ℝ) ^ m =
      (2 : ℝ) ^ (p / 2) * ((2 : ℝ) ^ (1 - p / 2)) ^ m := by
  rw [← Real.rpow_natCast (2 : ℝ) m, Real.div_rpow (by norm_num) (by positivity),
    ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast ((2 : ℝ) ^ (1 - p / 2)) m, ← Real.rpow_mul (by norm_num)]
  rw [div_mul_eq_mul_div, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
    ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2),
    ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  congr 1
  ring

theorem beta_finite_sum (hY : IsPreconnected (univ : Set Y)) (hH : μH[1] (univ : Set Y) ≠ ⊤)
    {A p : ℝ} (hA : 1 ≤ A) (hp : 2 < p) (X : ℤ → Set Y)
    (hsep : ∀ i, (X i).Pairwise fun z w => (2 : ℝ) ^ (-i) ≤ dist z w)
    (a : ℕ) (ha : A ≤ scale a) (E : Finset (ℤ × Y)) (hX : ∀ q ∈ E, q.2 ∈ X q.1) :
    ∑ q ∈ E, betaSquared q.2 (ballRadius A q.1) ^ (p / 2) * ballRadius A q.1 ≤
      davidSchulConstant a p * (μH[1] (univ : Set Y)).toReal := by
  classical
  let H := (μH[1] (univ : Set Y)).toReal
  let b := fun q : ℤ × Y => betaSquared q.2 (ballRadius A q.1)
  let s := fun q : ℤ × Y => ballRadius A q.1
  let D := E.filter (fun q => 0 < b q)
  let c := fun q => b q ^ (p / 2) * s q
  have hA₀ : 0 < A := zero_lt_one.trans_le hA
  have hp₀ : 0 < p / 2 := by linarith
  have hb (q : ℤ × Y) := betaSquared_bounds q.2 (ballRadius_pos hA₀ q.1)
  have hD : ∑ q ∈ D, c q = ∑ q ∈ E, c q := by
    refine Finset.sum_subset (Finset.filter_subset _ _) fun q hq hn => ?_
    have hz : b q = 0 := le_antisymm (le_of_not_gt fun h => hn (Finset.mem_filter.mpr ⟨hq,h⟩)) (hb q).1
    simp [c, hz, Real.zero_rpow hp₀.ne']
  let band := fun q : ℤ × Y =>
    if h : 0 < b q then (exists_dyadicBand h (hb q).2).choose else 0
  have hband (q : ℤ × Y) (hq : q ∈ D) :
      1 / 2 ^ band q < b q ∧ b q ≤ 2 / 2 ^ band q := by
    have h := (Finset.mem_filter.mp hq).2
    simpa only [band, dite_eq_left h] using (exists_dyadicBand h (hb q).2).choose_spec
  let M := D.image band
  let K := (8 : ℝ) * (2 : ℝ) ^ (p / 2) * chartConstant a * H
  let r := (2 : ℝ) ^ (1 - p / 2)
  have hr := ratio_bounds hp
  have hsum : ∑ q ∈ D, c q ≤ ∑ m ∈ M, K * (((m : ℝ) + 1) * r ^ m) := by
    have hsplit := Finset.sum_fiberwise_eq_sum_filter D M band c
    rw [Finset.filter_eq_self.mpr (fun q hq => Finset.mem_image_of_mem band hq)] at hsplit
    rw [← hsplit]
    refine Finset.sum_le_sum fun m _ => ?_
    let D' := D.filter (fun q => band q = m)
    have hL := beta_level_weight hY hH hA X hsep a m ha D'
      (fun q hq => hX q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
      (fun q hq => by
        have h := (hband q (Finset.mem_filter.mp hq).1).1
        rwa [(Finset.mem_filter.mp hq).2] at h)
    have h₀ : ∑ q ∈ D', c q ≤ (2 / (2 : ℝ) ^ m) ^ (p / 2) * ∑ q ∈ D', s q := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun q hq => ?_
      have h := (hband q (Finset.mem_filter.mp hq).1).2
      rw [(Finset.mem_filter.mp hq).2] at h
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (hb q).1 h hp₀.le) (ballRadius_pos hA₀ _).le
    have h₁ := mul_le_mul_of_nonneg_left hL
      (Real.rpow_nonneg (show 0 ≤ (2 / (2 : ℝ) ^ m) by positivity) (p / 2))
    have he : (2 / (2 : ℝ) ^ m) ^ (p / 2) * (8 * chartConstant a * ((m : ℝ) + 1) * 2 ^ m * H) =
        K * (((m : ℝ) + 1) * r ^ m) := by
      calc
        _ = ((2 / (2 : ℝ) ^ m) ^ (p / 2) * (2 : ℝ) ^ m) * (8 * chartConstant a * ((m : ℝ) + 1) * H) := by ring
        _ = _ := by rw [band_power]; dsimp [K, r]; ring
    exact h₀.trans (h₁.trans_eq he)
  have hupper : ∑ m ∈ M, K * (((m : ℝ) + 1) * r ^ m) ≤ K * ((1 - r)⁻¹ ^ (2 : ℕ)) := by
    have hh := weighted_geometric hr.1.le hr.2
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left
      ((hh.summable.sum_le_tsum M fun m _ => by positivity [hr.1]).trans_eq hh.tsum_eq)
      (by positivity [chartConstant_pos a, ENNReal.toReal_nonneg (a := μH[1] (univ : Set Y))])
  change ∑ q ∈ E, c q ≤ davidSchulConstant a p * H
  rw [← hD]
  exact (hsum.trans hupper).trans_eq (by
    unfold davidSchulConstant
    rw [inv_pow]
    dsimp only [K, r]
    ring)

theorem david_schul_explicit (hY : IsPreconnected (univ : Set Y))
    {A p : ℝ} (hA : 1 ≤ A) (hp : 2 < p) (X : ℤ → Set Y)
    (hsep : ∀ i, (X i).Pairwise fun z w => (2 : ℝ) ^ (-i) ≤ dist z w) (a : ℕ) (ha : A ≤ scale a) :
    (∑' q : {q : ℤ × Y // q.2 ∈ X q.1},
        ENNReal.ofReal (betaSquared q.1.2 (ballRadius A q.1.1) ^ (p / 2) * ballRadius A q.1.1)) ≤
        ENNReal.ofReal (davidSchulConstant a p) * μH[1] (univ : Set Y) := by
  classical
  have hA₀ := zero_lt_one.trans_le hA
  by_cases hH : μH[1] (univ : Set Y) = ⊤
  · rw [hH, ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr (davidSchulConstant_pos a hp))]
    exact le_top
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun E => ?_
  let c := fun (q : ℤ × Y) => betaSquared q.2 (ballRadius A q.1) ^ (p / 2) * ballRadius A q.1
  have hc (q : ℤ × Y) : 0 ≤ c q := by
    exact mul_nonneg (Real.rpow_nonneg (betaSquared_bounds q.2 (ballRadius_pos hA₀ q.1)).1 _)
      (ballRadius_pos hA₀ q.1).le
  have he := beta_finite_sum hY hH hA hp X hsep a ha (E.map ⟨Subtype.val, Subtype.val_injective⟩)
    (by rintro _ h; obtain ⟨q, _, rfl⟩ := Finset.mem_map.mp h; exact q.2)
  have h := ENNReal.ofReal_le_ofReal he
  rw [ENNReal.ofReal_mul (davidSchulConstant_pos a hp).le, ENNReal.ofReal_toReal hH,
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => hc _), Finset.sum_map] at h
  exact h

end Hausdorff

universe u

/-- **Theorem `thm:ds` of the paper: the David–Schul estimate without doubling.** For all `A ≥ 1` and
`p > 2` there is a constant `C > 0`, depending only on `A` and `p`, such that for every connected
metric space `Y` and all families `X i` of points with dyadic separation the sum of
`β∞(B(z, A 2^(-i))) ^ p * A 2^(-i)` over all `i` and `z ∈ X i` is at most `C` times the
one-dimensional Hausdorff measure of `Y`. The constant is `davidSchulConstant a p`, for the
natural number `a` determined by `A` (`david_schul_explicit`). The sum is over independently
indexed balls; the families `X i` need only satisfy dyadic separation, not a nesting, density or
doubling condition. -/
theorem david_schul_without_doubling {A p : ℝ} (hA : 1 ≤ A) (hp : 2 < p) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Y : Type u} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y],
        IsPreconnected (univ : Set Y) →
        ∀ X : ℤ → Set Y, (∀ i, (X i).Pairwise fun z w => (2 : ℝ) ^ (-i) ≤ dist z w) →
          (∑' q : {q : ℤ × Y // q.2 ∈ X q.1},
            ENNReal.ofReal (betaSquared q.1.2 (ballRadius A q.1.1) ^ (p / 2) *
              ballRadius A q.1.1)) ≤
            ENNReal.ofReal C * μH[1] (univ : Set Y) := by
  have hA₀ := zero_lt_one.trans_le hA
  let a := (roundUp A hA₀).toNat
  have ha : A ≤ scale a := (roundUp_spec A hA₀).2.trans
    (scale_strictMono.monotone (by dsimp [a]; rw [Int.ofNat_toNat]; exact le_max_left _ _))
  exact ⟨davidSchulConstant a p, davidSchulConstant_pos a hp,
    fun hY X hsep => david_schul_explicit hY hA hp X hsep a ha⟩

end DeterministicInsertion.Extension
