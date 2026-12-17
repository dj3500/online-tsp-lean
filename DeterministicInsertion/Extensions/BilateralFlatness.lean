module

public import DeterministicInsertion.Extensions.BilateralAlpha
public import DeterministicInsertion.Extensions.SampleWalk
public import DeterministicInsertion.Extensions.DavidSchul

/-!
# Bilateral flatness without doubling (Corollary `cor:alpha`)

For all `A ≥ 1` and `q > 1` there is a constant `C` such that for every connected metric space
`Y` and all families `X i` of points with pairwise distances at least `2^{-i}`, the sum of
`α(B(z, A 2^{-i}))^q · A 2^{-i}` over all `i` and `z ∈ X i` such that
`diam B(z, A 2^{-i}) < diam(Y) / 10` is at most `C · H¹(Y)` (`bilateral_flatness_without_doubling`).
In fact the restriction can be weakened to `B(z, A 2^{-i}) ≠ Y` (`bilateral_flatness_explicit`).

The proof follows the proof of Theorem `thm:ds`, with a closed walk through a finite sample
(`exists_sample_walk`) in place of the tour through a finite sample:
* `bilateralAlpha_le_sample`: Lemma `lem:alpha` for the tour curve of such a walk:
  `α(B(z, s)) ≤ 15 · 2^{-m} ε + 14 u / s` unless the sample point near `z` is irregular.
* `alpha_level_weight`: the balls with `α > 30 · 2^{-m} ε` have total radius at most
  `8 Π_a (m + 1) 2^m H¹(Y)` (the analog of Lemma `lem:beta-level`, using Lemma `lem:irregular`).
* `alpha_finite_sum`: grouping the balls by the least such `m` and summing over `m`.
-/

@[expose] public section

open Set MeasureTheory
open scoped BigOperators Classical ENNReal

namespace DeterministicInsertion.Extension

variable {Y : Type*} [MetricSpace Y]

section Levels

/-- The level of the balls of scale `i`: the level `j` with `r_{j-1} < A 2^{-i} ≤ r_j`, so that
`A 2^{-i} ≤ r_j < (3/2) A 2^{-i}` (as in the proof of Lemma `lem:beta-level`). -/
private noncomputable def ballLevel (A : ℝ) (hA : 0 < A) (i : ℤ) : ℤ :=
  roundUp (ballRadius A i) (ballRadius_pos hA i)

private theorem ballLevel_bounds {A : ℝ} (hA : 0 < A) (i : ℤ) :
    ballRadius A i ≤ scale (ballLevel A hA i) ∧
      scale (ballLevel A hA i) < (3 / 2) * ballRadius A i := by
  obtain ⟨h₁, h₂⟩ := roundUp_spec (ballRadius A i) (ballRadius_pos hA i)
  change scale (ballLevel A hA i - 1) < ballRadius A i at h₁
  rw [scale_pred] at h₁
  exact ⟨h₂, by linarith⟩

/-- Different scales have different levels: if `i < i'` then `s_i ≥ 2 s_{i'}`, whereas two radii
with the same level differ by a factor less than `3/2`. -/
private theorem ballLevel_injective {A : ℝ} (hA : 0 < A) : Function.Injective (ballLevel A hA) := by
  have h (i j : ℤ) (hij : i < j) : ballLevel A hA i ≠ ballLevel A hA j := by
    intro he
    have h₀ := ballLevel_bounds hA i
    have h₁ := ballLevel_bounds hA j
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

end Levels

/-- A finite set is `u`-separated for some `u > 0`. -/
private theorem exists_finset_separation (S : Finset Y) :
    ∃ u : ℝ, 0 < u ∧ (↑S : Set Y).Pairwise fun x y => u < dist x y := by
  let E := (S ×ˢ S).filter fun z => z.1 ≠ z.2
  rcases E.eq_empty_or_nonempty with hE | hE
  · refine ⟨1, by norm_num, ?_⟩
    intro x hx y hy hn
    have h : (x, y) ∈ E := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, hn⟩
    simp [hE] at h
  let W := E.image fun z => dist z.1 z.2
  have hW : W.Nonempty := hE.image _
  let d := W.min' hW
  have hp : 0 < d := by
    obtain ⟨⟨x, y⟩, hxy, he⟩ := Finset.mem_image.mp (W.min'_mem hW)
    change dist x y = d at he
    rw [← he]
    exact dist_pos.mpr (Finset.mem_filter.mp hxy).2
  refine ⟨d / 2, by positivity, ?_⟩
  intro x hx y hy hn
  have hm : dist x y ∈ W :=
    Finset.mem_image.mpr ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, hn⟩,
      rfl⟩
  have h := W.min'_le (dist x y) hm
  linarith

/-- **Lemma `lem:alpha` for a closed walk through a finite sample.** Let `V ⊆ Y` be finite with
every point of `Y` within `u` of `V`, and let `P` be a closed walk through `V` such that every point
of its tour curve is within `u` of (the image of) a point of `V`. Let `z ∈ Y` and `v ∈ V` with
`d(z, v) ≤ u`, let `s > 0`, `m ≥ 0`, and let `j` be a level with `s ≤ r_j ≤ (3/2) s` and
`2u ≤ r_j`. If `v` is not irregular at level `j` and precision `m` for the tour curve of `P`,
then `α(B(z, s)) ≤ 15 · 2^{-m} ε + 14 u / s`.

This is `bilateralAlpha_le_of_transfer` for the map `ι` that sends `z` to (the image of) `v` and
every other `y ∈ Y` to (the image of) a point of `V` within `u` of `y`: it has distortion
`δ ≤ 2u`, and every point of the curve is within `ρ = 2u` of a point `ι(w)`, `w ∈ V`. -/
theorem bilateralAlpha_le_sample {V : Finset Y} (P : OfflineTour V) {u : ℝ} (hu : 0 ≤ u)
    (hcover : ∀ x : Y, ∃ v ∈ V, dist x v ≤ u)
    (hnear : ∀ t ∈ Icc 0 P.length, ∃ v ∈ V, dist (P.walk t) (distanceVertex V v) ≤ u)
    {z v : Y} (hv : v ∈ V) (hzv : dist z v ≤ u) {s : ℝ} {m : ℕ} {j : ℤ} (hs : 0 < s)
    (hsj : s ≤ scale j) (hjs : scale j ≤ (3 / 2) * s) (huj : 2 * u ≤ scale j)
    (hreg : ¬ Irregular P.frame m j (distanceVertex V v)) :
    bilateralAlpha z s ≤ ENNReal.ofReal (15 * precision m + 14 * u / s) := by
  let π : Y → Y := fun y => if y = z then v else Classical.choose (hcover y)
  have hπV (y : Y) : π y ∈ V := by
    by_cases h : y = z
    · simpa [π, h] using hv
    · simpa [π, h] using (Classical.choose_spec (hcover y)).1
  have hπ (y : Y) : dist y (π y) ≤ u := by
    by_cases h : y = z
    · simpa [π, h] using hzv
    · simpa [π, h] using (Classical.choose_spec (hcover y)).2
  let ι : Y → (V → ℝ) := fun y => distanceVertex V (π y)
  have hdist (x y : Y) : |dist (ι x) (ι y) - dist x y| ≤ 2 * u := by
    change |dist (distanceVertex V (π x)) (distanceVertex V (π y)) - dist x y| ≤ 2 * u
    rw [distanceVertex_eq V (hπV x)]
    have h₁ := dist_triangle4 (π x) x y (π y)
    have h₂ := dist_triangle4 x (π x) (π y) y
    rw [dist_comm (π x) x] at h₁
    rw [dist_comm (π y) y] at h₂
    exact abs_le.mpr ⟨by linarith [hπ x, hπ y], by linarith [hπ x, hπ y]⟩
  have hon (y : Y) : ι y ∈ P.frame.walk '' Icc 0 P.frame.length :=
    P.frame.visited (Finset.mem_coe.mpr (P.mem_sites.mpr ⟨π y, hπV y, rfl⟩))
  have hnear' (t : ℝ) (ht : t ∈ Icc 0 P.frame.length) :
      ∃ y, dist (P.frame.walk t) (ι y) ≤ 2 * u := by
    obtain ⟨w, hw, hwt⟩ := hnear t ht
    refine ⟨w, ?_⟩
    have h := dist_triangle (P.walk t) (distanceVertex V w) (distanceVertex V (π w))
    rw [distanceVertex_eq V hw] at h
    change dist (P.walk t) (distanceVertex V (π w)) ≤ 2 * u
    linarith [hπ w]
  have hz : ι z = distanceVertex V v := by simp [ι, π]
  have h := bilateralAlpha_le_of_transfer P.frame ι (by linarith) (by linarith) hdist hon hnear'
    hs hsj huj huj (by rwa [hz])
  refine h.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [div_le_iff₀ hs, add_mul, div_mul_cancel₀ _ hs.ne']
  have := mul_le_mul_of_nonneg_left hjs (precision_pos m).le
  nlinarith [precision_pos m]

section Hausdorff

variable [MeasurableSpace Y] [BorelSpace Y]

/-- **Balls with large `α`-numbers** (the analog of Lemma `lem:beta-level`). Let `Y` be a connected
metric space with `H = H¹(Y) < ∞`, let `A ≥ 1`, and for every `i ∈ ℤ` let `X i ⊆ Y` be a set of
points with pairwise distances at least `2^{-i}`. Let `a, m ≥ 0` be integers with `A ≤ r_a`. Let
`E` be a finite set of pairs `(i, z)` with `z ∈ X i`, `B(z, s_i) ≠ Y` (where `s_i = A 2^{-i}`), and
`α(B(z, s_i)) > 30 · 2^{-m} ε`. Then `∑_{(i,z) ∈ E} s_i ≤ 8 Π_a (m + 1) 2^m H`.

Proof. For every pair choose a point `w` with `d(z, w) ≥ s_i` (it exists since `B(z, s_i) ≠ Y`),
let `S` be the set of all centers `z` and all chosen points `w`, and let `u > 0` be so small that
`S` is `u`-separated and `u ≤ 2^{-m} ε s_i` for all pairs. Take the closed walk of
`exists_sample_walk` through a `u`-net `V ⊇ S`; its length is `L ≤ 8H`. Let `j(i)` be the level
with `s_i ≤ r_{j(i)} < (3/2) s_i`.
* *Irregular sites.* By `bilateralAlpha_le_sample` (with `v = z`), if `z` were not irregular at
  level `j(i)` and precision `m`, then `α(B(z, s_i)) ≤ 15 · 2^{-m} ε + 14 u / s_i ≤ 29 · 2^{-m} ε`.
* *Levels.* The walk passes through `z` and `w`, so `L ≥ 2 d(z, w) ≥ 2 s_i > r_{j(i)}`.
* *Separation.* As in the proof of Lemma `lem:beta-level`, the centers with the same level are
  `(2/3) r_{j-a}`-separated, and `(i, z) ↦ (j(i), z)` is injective.
So Lemma `lem:irregular` (`irregular_weight_variable`) gives the bound. -/
theorem alpha_level_weight (hY : IsPreconnected (univ : Set Y))
    (hH : μH[1] (univ : Set Y) ≠ ⊤) {A : ℝ} (hA : 1 ≤ A) (X : ℤ → Set Y)
    (hsep : ∀ i, (X i).Pairwise fun z w => (2 : ℝ) ^ (-i) ≤ dist z w)
    (a m : ℕ) (ha : A ≤ scale a) (E : Finset (ℤ × Y))
    (hX : ∀ p ∈ E, p.2 ∈ X p.1)
    (hproper : ∀ p ∈ E, Metric.ball p.2 (ballRadius A p.1) ≠ univ)
    (hlarge : ∀ p ∈ E,
      ENNReal.ofReal (30 * precision m) < bilateralAlpha p.2 (ballRadius A p.1)) :
    ∑ p ∈ E, ballRadius A p.1 ≤
      8 * chartConstant a * ((m : ℝ) + 1) * 2 ^ m * (μH[1] (univ : Set Y)).toReal := by
  classical
  rcases E.eq_empty_or_nonempty with hE | hE
  · rw [hE, Finset.sum_empty]
    positivity [chartConstant_pos a]
  have hA₀ : 0 < A := zero_lt_one.trans_le hA
  have hη := precision_pos m
  let j := ballLevel A hA₀
  have hfar (p : E) : ∃ w : Y, ballRadius A p.1.1 ≤ dist p.1.2 w := by
    by_contra! h
    exact hproper p p.2 (eq_univ_of_forall fun y => by
      rw [Metric.mem_ball, dist_comm]; exact h y)
  choose w hw using hfar
  let S := (Finset.univ : Finset E).biUnion fun p => ({p.1.2, w p} : Finset Y)
  have hzS (p : E) : p.1.2 ∈ S := Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, by simp⟩
  have hwS (p : E) : w p ∈ S := Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, by simp⟩
  obtain ⟨p₀, hp₀⟩ := id hE
  have hS : 1 < S.card := by
    have hne : p₀.2 ≠ w ⟨p₀, hp₀⟩ := by
      intro h
      have := hw ⟨p₀, hp₀⟩
      rw [← h, dist_self] at this
      exact (not_le.mpr (ballRadius_pos hA₀ p₀.1)) this
    exact Finset.one_lt_card.mpr ⟨_, hzS ⟨p₀, hp₀⟩, _, hwS ⟨p₀, hp₀⟩, hne⟩
  obtain ⟨u₀, hu₀, hSsep⟩ := exists_finset_separation S
  let R := E.image fun p => ballRadius A p.1
  have hR : R.Nonempty := hE.image _
  have hRpos : 0 < R.min' hR := by
    obtain ⟨p, _, hp⟩ := Finset.mem_image.mp (R.min'_mem hR)
    rw [← hp]
    exact ballRadius_pos hA₀ _
  let u := min u₀ (precision m * R.min' hR)
  have hu : 0 < u := lt_min hu₀ (mul_pos hη hRpos)
  have hSsep' : (↑S : Set Y).Pairwise fun x y => u < dist x y :=
    fun x hx y hy hxy => (min_le_left _ _).trans_lt (hSsep hx hy hxy)
  have hus (p : E) : u ≤ precision m * ballRadius A p.1.1 :=
    (min_le_right _ _).trans (mul_le_mul_of_nonneg_left
      (R.min'_le _ (Finset.mem_image_of_mem _ p.2)) hη.le)
  obtain ⟨V, hSV, -, hcover, P, hlen, hnear⟩ := exists_sample_walk hY hH hu S hS hSsep'
  let F := P.frame
  let center := fun p : E => distanceVertex V p.1.2
  let lev := fun p : E => j p.1.1
  have hcenter (p : E) : center p ∈ F.sites :=
    Finset.mem_coe.mpr (P.mem_sites.mpr ⟨p.1.2, hSV (hzS p), rfl⟩)
  have hirr (p : E) : Irregular F m (lev p) (center p) := by
    by_contra hreg
    have hb := ballLevel_bounds hA₀ p.1.1
    have hs := ballRadius_pos hA₀ p.1.1
    have hη₁ := precision_le_one m
    have hup := hus p
    have hηε : precision m ≤ 1 / 100000000 :=
      (div_le_self ε_pos.le (one_le_pow₀ (by norm_num))).trans_eq (by norm_num [ε])
    have h := bilateralAlpha_le_sample P hu.le hcover hnear (hSV (hzS p))
      (by rw [dist_self]; exact hu.le) hs hb.1 hb.2.le
      (by nlinarith [hb.1]) hreg
    have h₂ : 15 * precision m + 14 * u / ballRadius A p.1.1 ≤ 29 * precision m := by
      have : 14 * u / ballRadius A p.1.1 ≤ 14 * precision m := by
        rw [div_le_iff₀ hs]; linarith
      linarith
    exact absurd (hlarge p p.2) (not_lt.mpr (h.trans (ENNReal.ofReal_le_ofReal (by linarith))))
  let J := (Finset.univ : Finset E).image lev
  let T := fun k => ((Finset.univ : Finset E).filter fun p => lev p = k).image center
  have hJ (k : ℤ) (hk : k ∈ J) : scale k ≤ F.length := by
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hk
    have hw' : distanceVertex V (w p) ∈ F.walk '' Icc 0 F.length :=
      F.visited (Finset.mem_coe.mpr (P.mem_sites.mpr ⟨w p, hSV (hwS p), rfl⟩))
    have hd := closed_walk_diameter F.closed F.speed (F.visited (hcenter p)) hw'
    change dist (distanceVertex V p.1.2) (distanceVertex V (w p)) ≤ F.length / 2 at hd
    rw [distanceVertex_eq V (hSV (hzS p))] at hd
    have hb := ballLevel_bounds hA₀ p.1.1
    have := hw p
    change scale (j p.1.1) ≤ F.length
    linarith [ballRadius_pos hA₀ p.1.1]
  have hT (k : ℤ) (_ : k ∈ J) (x : V → ℝ) (hx : x ∈ T k) : x ∈ F.sites := by
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hx
    exact hcenter p
  have hs' (k : ℤ) (_ : k ∈ J) : (↑(T k) : Set (V → ℝ)).Pairwise
      fun x y => (2 / 3) * scale (k - a) < dist x y := by
    intro x hx y hy hne
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hy
    have hp' := (Finset.mem_filter.mp hp).2
    have hr' := (Finset.mem_filter.mp hr).2
    have hi : p.1.1 = r.1.1 := ballLevel_injective hA₀ (hp'.trans hr'.symm)
    have hnr : p.1.2 ≠ r.1.2 := fun he => hne (congrArg (distanceVertex V) he)
    have hse := hsep p.1.1 (hX p p.2) (hi.symm ▸ hX r r.2) hnr
    change _ < dist (distanceVertex V p.1.2) (distanceVertex V r.1.2)
    rw [distanceVertex_eq V (hSV (hzS p))]
    have h₀ : scale k < (3 / 2) * ballRadius A p.1.1 := by
      rw [← hp']; exact (ballLevel_bounds hA₀ p.1.1).2
    have hh : scale (k - a) * scale a = scale k := by rw [← scale_add, sub_add_cancel]
    have hmul := mul_le_mul_of_nonneg_left ha (scale_pos (k - a)).le
    have ht : (2 / 3) * scale (k - a) < (2 : ℝ) ^ (-p.1.1) := by
      apply (mul_lt_mul_iff_right₀ hA₀).mp
      unfold ballRadius at h₀
      nlinarith only [h₀, hh, hmul]
    exact ht.trans_le hse
  have hweight := irregular_weight_variable F m a J T hJ hT hs'
    (by intro k hk x hx; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
        simpa only [(Finset.mem_filter.mp hp).2] using hirr p)
  let dest : E → Σ _ : ℤ, (V → ℝ) := fun p => ⟨lev p, center p⟩
  have hd : Function.Injective dest := by
    intro p r he
    have hi : p.1.1 = r.1.1 := ballLevel_injective hA₀ (congrArg Sigma.fst he)
    have hj := congrArg (fun x : Σ _ : ℤ, (V → ℝ) => x.2) he
    change distanceVertex V p.1.2 = distanceVertex V r.1.2 at hj
    have h₀ := distanceVertex_eq V (b := r.1.2) (hSV (hzS p))
    rw [hj, dist_self] at h₀
    exact Subtype.ext (Prod.ext hi (dist_eq_zero.mp h₀.symm))
  have hc : ∑ p ∈ E, ballRadius A p.1 ≤ ∑ k ∈ J, scale k * (T k).card := by
    rw [← Finset.sum_attach (s := E) (f := fun p => ballRadius A p.1)]
    calc
      _ ≤ ∑ d ∈ J.sigma T, scale d.1 := by
        refine Finset.sum_le_sum_of_injOn dest hd.injOn ?_
          (fun p _ => (ballLevel_bounds hA₀ p.1.1).1) (fun d _ _ => (scale_pos d.1).le)
        intro d hd
        obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hd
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

end Hausdorff

/-- The constant of Corollary `cor:alpha`:
`C(A, q) = 8 · 3^q · Π_a / (1 - 2^{1-q})²`, where `a ≥ 0` is an integer with `r_a ≥ A`. -/
noncomputable def alphaConstant (a : ℕ) (q : ℝ) : ℝ :=
  8 * (3 : ℝ) ^ q * chartConstant a / (1 - (2 : ℝ) ^ (1 - q)) ^ (2 : ℕ)

private theorem alpha_ratio_bounds {q : ℝ} (hq : 1 < q) :
    0 < (2 : ℝ) ^ (1 - q) ∧ (2 : ℝ) ^ (1 - q) < 1 := by
  refine ⟨Real.rpow_pos_of_pos (by norm_num) _, ?_⟩
  simpa only [Real.rpow_zero] using Real.rpow_lt_rpow_of_exponent_lt
    (by norm_num : (1 : ℝ) < 2) (show 1 - q < 0 by linarith)

theorem alphaConstant_pos (a : ℕ) {q : ℝ} (hq : 1 < q) : 0 < alphaConstant a q := by
  have h := (alpha_ratio_bounds hq).2
  unfold alphaConstant
  exact div_pos (by positivity [chartConstant_pos a]) (pow_pos (sub_pos.mpr h) _)

/-- `∑_{m ≥ 0} (m + 1) r^m = (1 - r)^{-2}` for `0 ≤ r < 1`. -/
private theorem weighted_geometric' {r : ℝ} (h₀ : 0 ≤ r) (hr : r < 1) :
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

/-- `(3 / 2^m)^q · 2^m = 3^q (2^{1-q})^m`. -/
private theorem alpha_band_power (q : ℝ) (m : ℕ) :
    (3 / (2 : ℝ) ^ m) ^ q * (2 : ℝ) ^ m = (3 : ℝ) ^ q * ((2 : ℝ) ^ (1 - q)) ^ m := by
  rw [Real.div_rpow (by norm_num) (by positivity), ← Real.rpow_natCast (2 : ℝ) m,
    ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast ((2 : ℝ) ^ (1 - q)) m,
    ← Real.rpow_mul (by norm_num), div_mul_eq_mul_div, mul_div_assoc,
    ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
  congr 2
  ring

section Hausdorff

variable [MeasurableSpace Y] [BorelSpace Y]

/-- **Corollary `cor:alpha` for a finite set of balls.** Let `Y` be a connected metric space with
`H = H¹(Y) < ∞`, let `A ≥ 1`, `q > 1`, and let `X i` be sets of points with pairwise distances at
least `2^{-i}`. Let `a ≥ 0` with `A ≤ r_a`, and let `E` be a finite set of pairs `(i, z)` with
`z ∈ X i` and `B(z, s_i) ≠ Y`. Then `∑_{(i,z) ∈ E} α(B(z, s_i))^q s_i ≤ C(A, q) H` with
`C(A, q) = alphaConstant a q`.

Proof. Discard the pairs with `α = 0`. For every other pair, let `m ≥ 0` be the least integer
with `α > 30 · 2^{-m} ε`. Then `α ≤ 3 · 2^{-m}`: for `m = 0` since `α ≤ 3`, and for `m ≥ 1`
since `α ≤ 30 · 2^{1-m} ε`. By `alpha_level_weight`, the radii of the pairs with a given `m` add
up to at most `8 Π_a (m + 1) 2^m H`, so these pairs contribute at most
`(3 · 2^{-m})^q · 8 Π_a (m + 1) 2^m H = 8 · 3^q Π_a H (m + 1) (2^{1-q})^m`. Since `q > 1`,
`∑_{m ≥ 0} (m + 1) (2^{1-q})^m = (1 - 2^{1-q})^{-2}`. -/
theorem alpha_finite_sum (hY : IsPreconnected (univ : Set Y)) (hH : μH[1] (univ : Set Y) ≠ ⊤)
    {A q : ℝ} (hA : 1 ≤ A) (hq : 1 < q) (X : ℤ → Set Y)
    (hsep : ∀ i, (X i).Pairwise fun z w => (2 : ℝ) ^ (-i) ≤ dist z w)
    (a : ℕ) (ha : A ≤ scale a) (E : Finset (ℤ × Y)) (hX : ∀ p ∈ E, p.2 ∈ X p.1)
    (hproper : ∀ p ∈ E, Metric.ball p.2 (ballRadius A p.1) ≠ univ) :
    ∑ p ∈ E, (bilateralAlpha p.2 (ballRadius A p.1)).toReal ^ q * ballRadius A p.1 ≤
      alphaConstant a q * (μH[1] (univ : Set Y)).toReal := by
  classical
  let H := (μH[1] (univ : Set Y)).toReal
  have hA₀ : 0 < A := zero_lt_one.trans_le hA
  have hq₀ : 0 < q := by linarith
  let b := fun p : ℤ × Y => (bilateralAlpha p.2 (ballRadius A p.1)).toReal
  let s := fun p : ℤ × Y => ballRadius A p.1
  let c := fun p => b p ^ q * s p
  have hb₀ (p : ℤ × Y) : 0 ≤ b p := ENNReal.toReal_nonneg
  have hb₃ (p : ℤ × Y) : b p ≤ 3 :=
    ENNReal.toReal_le_of_le_ofReal (by norm_num)
      ((bilateralAlpha_le_three p.2 (ballRadius_pos hA₀ p.1)).trans_eq (by norm_num))
  let D := E.filter (fun p => 0 < b p)
  have hD : ∑ p ∈ D, c p = ∑ p ∈ E, c p := by
    refine Finset.sum_subset (Finset.filter_subset _ _) fun p hp hn => ?_
    have hz : b p = 0 :=
      le_antisymm (le_of_not_gt fun h => hn (Finset.mem_filter.mpr ⟨hp, h⟩)) (hb₀ p)
    simp [c, hz, Real.zero_rpow hq₀.ne']
  have hex (p : ℤ × Y) (hp : 0 < b p) : ∃ m : ℕ, 30 * precision m < b p := by
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (30 * ε / b p) (by norm_num : (1 : ℝ) < 2)
    refine ⟨m, ?_⟩
    unfold precision
    rw [div_lt_iff₀ hp] at hm
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    linarith
  let band := fun p : ℤ × Y => if h : 0 < b p then Nat.find (hex p h) else 0
  have hband (p : ℤ × Y) (hp : p ∈ D) :
      30 * precision (band p) < b p ∧ b p ≤ 3 / 2 ^ (band p) := by
    have hpos := (Finset.mem_filter.mp hp).2
    have hbp : band p = Nat.find (hex p hpos) := by simp [band, hpos]
    refine ⟨hbp ▸ Nat.find_spec (hex p hpos), ?_⟩
    rcases Nat.eq_zero_or_pos (band p) with h0 | h1
    · rw [h0, pow_zero, div_one]
      exact hb₃ p
    · obtain ⟨k, hk⟩ : ∃ k, band p = k + 1 := ⟨band p - 1, by omega⟩
      have hmin := not_lt.mp (Nat.find_min (hex p hpos) (show k < Nat.find (hex p hpos) by omega))
      rw [hk]
      have h2 : (0 : ℝ) < 2 ^ k := by positivity
      unfold precision at hmin
      rw [mul_div_assoc', le_div_iff₀ h2] at hmin
      rw [pow_succ, le_div_iff₀ (by positivity)]
      calc b p * (2 ^ k * 2) = 2 * (b p * 2 ^ k) := by ring
        _ ≤ 2 * (30 * ε) := by linarith
        _ ≤ 3 := by norm_num [ε]
  let M := D.image band
  let K := (8 : ℝ) * (3 : ℝ) ^ q * chartConstant a * H
  let r := (2 : ℝ) ^ (1 - q)
  have hr := alpha_ratio_bounds hq
  have hsum : ∑ p ∈ D, c p ≤ ∑ m ∈ M, K * (((m : ℝ) + 1) * r ^ m) := by
    have hsplit := Finset.sum_fiberwise_eq_sum_filter D M band c
    rw [Finset.filter_eq_self.mpr (fun p hp => Finset.mem_image_of_mem band hp)] at hsplit
    rw [← hsplit]
    refine Finset.sum_le_sum fun m _ => ?_
    let D' := D.filter (fun p => band p = m)
    have hL := alpha_level_weight hY hH hA X hsep a m ha D'
      (fun p hp => hX p (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1)
      (fun p hp => hproper p (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1)
      (fun p hp => by
        have h := (hband p (Finset.mem_filter.mp hp).1).1
        rw [(Finset.mem_filter.mp hp).2] at h
        rw [← ENNReal.ofReal_toReal (bilateralAlpha_ne_top p.2 (ballRadius_pos hA₀ p.1))]
        exact (ENNReal.ofReal_lt_ofReal_iff
          ((mul_pos (by norm_num) (precision_pos m)).trans h)).mpr h)
    have h₀ : ∑ p ∈ D', c p ≤ (3 / (2 : ℝ) ^ m) ^ q * ∑ p ∈ D', s p := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun p hp => ?_
      have h := (hband p (Finset.mem_filter.mp hp).1).2
      rw [(Finset.mem_filter.mp hp).2] at h
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (hb₀ p) h hq₀.le)
        (ballRadius_pos hA₀ _).le
    have h₁ := mul_le_mul_of_nonneg_left hL
      (Real.rpow_nonneg (show 0 ≤ (3 / (2 : ℝ) ^ m) by positivity) q)
    have he : (3 / (2 : ℝ) ^ m) ^ q * (8 * chartConstant a * ((m : ℝ) + 1) * 2 ^ m * H) =
        K * (((m : ℝ) + 1) * r ^ m) := by
      calc
        _ = ((3 / (2 : ℝ) ^ m) ^ q * (2 : ℝ) ^ m) * (8 * chartConstant a * ((m : ℝ) + 1) * H) := by
          ring
        _ = _ := by rw [alpha_band_power]; dsimp [K, r]; ring
    exact h₀.trans (h₁.trans_eq he)
  have hupper : ∑ m ∈ M, K * (((m : ℝ) + 1) * r ^ m) ≤ K * ((1 - r)⁻¹ ^ (2 : ℕ)) := by
    have hh := weighted_geometric' hr.1.le hr.2
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left
      ((hh.summable.sum_le_tsum M fun m _ => by positivity [hr.1]).trans_eq hh.tsum_eq)
      (by positivity [chartConstant_pos a, ENNReal.toReal_nonneg (a := μH[1] (univ : Set Y))])
  change ∑ p ∈ E, c p ≤ alphaConstant a q * H
  rw [← hD]
  exact (hsum.trans hupper).trans_eq (by
    unfold alphaConstant
    rw [inv_pow]
    dsimp only [K, r]
    ring)

/-- **Corollary `cor:alpha` with an explicit constant, for all balls other than `Y`.** For every
connected metric space `Y`, `A ≥ 1`, `q > 1`, and sets `X i` with pairwise distances at least
`2^{-i}`, the sum in `[0, ∞]` of `α(B(z, s_i))^q · s_i`, `s_i = A 2^{-i}`, over all pairs `(i, z)`
with `z ∈ X i` and `B(z, s_i) ≠ Y` is at most `C(A, q) H¹(Y)`, where `C(A, q) = alphaConstant a q`
for any integer `a ≥ 0` with `r_a ≥ A`. The sum is the supremum of its finite subsums, which are
bounded by `alpha_finite_sum`. -/
theorem bilateral_flatness_explicit (hY : IsPreconnected (univ : Set Y))
    {A q : ℝ} (hA : 1 ≤ A) (hq : 1 < q) (X : ℤ → Set Y)
    (hsep : ∀ i, (X i).Pairwise fun z w => (2 : ℝ) ^ (-i) ≤ dist z w) (a : ℕ)
    (ha : A ≤ scale a) :
    (∑' p : {p : ℤ × Y // p.2 ∈ X p.1 ∧ Metric.ball p.2 (ballRadius A p.1) ≠ univ},
        bilateralAlpha p.1.2 (ballRadius A p.1.1) ^ q * ENNReal.ofReal (ballRadius A p.1.1)) ≤
      ENNReal.ofReal (alphaConstant a q) * μH[1] (univ : Set Y) := by
  classical
  have hA₀ := zero_lt_one.trans_le hA
  by_cases hH : μH[1] (univ : Set Y) = ⊤
  · rw [hH, ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr (alphaConstant_pos a hq))]
    exact le_top
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun E => ?_
  have hterm (p : ℤ × Y) :
      bilateralAlpha p.2 (ballRadius A p.1) ^ q * ENNReal.ofReal (ballRadius A p.1) =
        ENNReal.ofReal ((bilateralAlpha p.2 (ballRadius A p.1)).toReal ^ q *
          ballRadius A p.1) := by
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg ENNReal.toReal_nonneg _),
      ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by linarith),
      ENNReal.ofReal_toReal (bilateralAlpha_ne_top _ (ballRadius_pos hA₀ _))]
  have he := alpha_finite_sum hY hH hA hq X hsep a ha
    (E.map ⟨Subtype.val, Subtype.val_injective⟩)
    (by rintro _ h; obtain ⟨p, _, rfl⟩ := Finset.mem_map.mp h; exact p.2.1)
    (by rintro _ h; obtain ⟨p, _, rfl⟩ := Finset.mem_map.mp h; exact p.2.2)
  have h := ENNReal.ofReal_le_ofReal he
  rw [ENNReal.ofReal_mul (alphaConstant_pos a hq).le, ENNReal.ofReal_toReal hH,
    ENNReal.ofReal_sum_of_nonneg (fun p _ => mul_nonneg (Real.rpow_nonneg
      ENNReal.toReal_nonneg _) (ballRadius_pos hA₀ _).le), Finset.sum_map] at h
  simp only [hterm]
  exact h

end Hausdorff

/-- A ball whose diameter is less than a tenth of the diameter of the space is not the whole
space (with diameters in `[0, ∞]`: if the space is unbounded, every ball qualifies). -/
theorem ball_ne_univ_of_ediam_lt {z : Y} {s : ℝ}
    (h : Metric.ediam (Metric.ball z s) < Metric.ediam (univ : Set Y) / 10) :
    Metric.ball z s ≠ univ := by
  intro hb
  rw [hb] at h
  exact (not_lt_of_ge (ENNReal.div_le_of_le_mul (le_mul_of_one_le_right' (by norm_num)))) h

universe u

/-- **Corollary `cor:alpha` (bilateral flatness without doubling).** For all `A ≥ 1` and `q > 1`
there is a constant `C > 0`, depending only on `A` and `q`, with the following property. Let `Y`
be a connected metric space, and for every integer `i` let `X i` be a set of points of `Y` with
pairwise distances at least `2^{-i}`. Then the sum of `α(B(z, A 2^{-i}))^q · A 2^{-i}` over all
`i ∈ ℤ` and `z ∈ X i` such that `diam B(z, A 2^{-i}) < diam(Y) / 10` is at most `C · H¹(Y)`.

Here `α` is the bilateral flatness number of David and Toro of the open ball
(`bilateralAlpha`), the sum and the measure are in `[0, ∞]`, and diameters are taken in `[0, ∞]`
(`Metric.ediam`), so that for unbounded `Y` every ball qualifies; then `H¹(Y) = ∞` and the bound
is trivial. No compactness, completeness, nesting, density, or doubling condition is assumed.
The constant is `alphaConstant a q` (`bilateral_flatness_explicit`, which only needs
`B(z, A 2^{-i}) ≠ Y`). -/
theorem bilateral_flatness_without_doubling {A q : ℝ} (hA : 1 ≤ A) (hq : 1 < q) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Y : Type u} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y],
        IsPreconnected (univ : Set Y) →
        ∀ X : ℤ → Set Y, (∀ i, (X i).Pairwise fun z w => (2 : ℝ) ^ (-i) ≤ dist z w) →
          (∑' p : {p : ℤ × Y // p.2 ∈ X p.1 ∧
              Metric.ediam (Metric.ball p.2 (A * (2 : ℝ) ^ (-p.1))) <
                Metric.ediam (univ : Set Y) / 10},
            bilateralAlpha p.1.2 (A * (2 : ℝ) ^ (-p.1.1)) ^ q *
              ENNReal.ofReal (A * (2 : ℝ) ^ (-p.1.1))) ≤
            ENNReal.ofReal C * μH[1] (univ : Set Y) := by
  have hA₀ := zero_lt_one.trans_le hA
  let a := (roundUp A hA₀).toNat
  have ha : A ≤ scale a := (roundUp_spec A hA₀).2.trans
    (scale_strictMono.monotone (by dsimp [a]; rw [Int.ofNat_toNat]; exact le_max_left _ _))
  refine ⟨alphaConstant a q, alphaConstant_pos a hq, fun {Y} _ _ _ hY X hsep => ?_⟩
  refine le_trans ?_ (bilateral_flatness_explicit hY hA hq X hsep a ha)
  let f : {p : ℤ × Y // p.2 ∈ X p.1 ∧
      Metric.ediam (Metric.ball p.2 (A * (2 : ℝ) ^ (-p.1))) < Metric.ediam (univ : Set Y) / 10} →
      {p : ℤ × Y // p.2 ∈ X p.1 ∧ Metric.ball p.2 (ballRadius A p.1) ≠ univ} :=
    fun p => ⟨p.1, p.2.1, ball_ne_univ_of_ediam_lt p.2.2⟩
  have hf : Function.Injective f := fun p r h => by
    have h' := congrArg Subtype.val h
    exact Subtype.ext h'
  exact ENNReal.tsum_comp_le_tsum_of_injective hf
    (fun p => bilateralAlpha p.1.2 (ballRadius A p.1.1) ^ q *
      ENNReal.ofReal (ballRadius A p.1.1))

end DeterministicInsertion.Extension
