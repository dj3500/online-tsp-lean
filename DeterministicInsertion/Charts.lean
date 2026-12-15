module

public import DeterministicInsertion.Algorithm

/-! Local order, orientation, and ordered defects in approximate line charts. -/

@[expose] public section

namespace DeterministicInsertion

variable {α : Type*} [PseudoMetricSpace α]

def ChartOn (f : α → ℝ) (s : Set α) (e : ℝ) : Prop :=
  ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → abs (dist x y - |f x - f y|) ≤ e

variable {f g : α → ℝ} {s t : Set α} {e : ℝ}

theorem ChartOn.bounds (h : ChartOn f s e) {x y : α} (hx : x ∈ s) (hy : y ∈ s) :
    |f x - f y| - e ≤ dist x y ∧ dist x y ≤ |f x - f y| + e := by
  have ⟨hl, hh⟩ := abs_le.mp (h hx hy)
  constructor <;> linarith

theorem ChartOn.reflect (h : ChartOn f s e) : ChartOn (fun x => -f x) s e := by
  intro x hx y hy
  simpa only [neg_sub_neg, abs_sub_comm (f y) (f x)] using h hx hy

theorem ChartOn.distinguishes (h : ChartOn f s e) {x y : α} (hx : x ∈ s) (hy : y ∈ s)
    (hd : e < dist x y) : f x ≠ f y := by
  intro he
  have hu := (h.bounds hx hy).2
  rw [he, sub_self, abs_zero, zero_add] at hu
  exact (not_lt_of_ge hu) hd

theorem ChartOn.same_side (h : ChartOn f s e) {a b c : α}
    (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s)
    (hbfar : 4 * e < dist a b) (hcfar : 4 * e < dist a c) :
    dist b c ≤ max (dist a b) (dist a c) ↔ (f a < f b ↔ f a < f c) := by
  have hab := h.bounds ha hb
  have hac := h.bounds ha hc
  have hbc := h.bounds hb hc
  have he : 0 ≤ e := (abs_nonneg _).trans (h ha ha)
  by_cases hb' : f a < f b <;> by_cases hc' : f a < f c <;>
    simp only [hb', hc', iff_true, iff_false, not_true_eq_false]
  · rw [abs_of_nonpos (by linarith : f a - f b ≤ 0)] at hab
    rw [abs_of_nonpos (by linarith : f a - f c ≤ 0)] at hac
    by_cases hbc' : f b ≤ f c
    · rw [abs_of_nonpos (sub_nonpos.mpr hbc')] at hbc
      exact (show dist b c ≤ dist a c by linarith [hab.2, hac.1, hbc.2]).trans
        (le_max_right _ _)
    · rw [abs_of_nonneg (by linarith : 0 ≤ f b - f c)] at hbc
      exact (show dist b c ≤ dist a b by linarith [hab.1, hac.2, hbc.2]).trans
        (le_max_left _ _)
  · rw [abs_of_nonpos (by linarith : f a - f b ≤ 0)] at hab
    rw [abs_of_nonneg (by linarith : 0 ≤ f a - f c)] at hac
    rw [abs_of_nonneg (by linarith : 0 ≤ f b - f c)] at hbc
    exact not_le_of_gt (max_lt_iff.mpr
      ⟨by linarith [hab.2, hac.2, hbc.1], by linarith [hab.2, hac.2, hbc.1]⟩)
  · rw [abs_of_nonneg (by linarith : 0 ≤ f a - f b)] at hab
    rw [abs_of_nonpos (by linarith : f a - f c ≤ 0)] at hac
    rw [abs_of_nonpos (by linarith : f b - f c ≤ 0)] at hbc
    exact not_le_of_gt (max_lt_iff.mpr
      ⟨by linarith [hab.2, hac.2, hbc.1], by linarith [hab.2, hac.2, hbc.1]⟩)
  · rw [abs_of_nonneg (by linarith : 0 ≤ f a - f b)] at hab
    rw [abs_of_nonneg (by linarith : 0 ≤ f a - f c)] at hac
    by_cases hbc' : f b ≤ f c
    · rw [abs_of_nonpos (sub_nonpos.mpr hbc')] at hbc
      exact (show dist b c ≤ dist a b by linarith [hab.1, hac.2, hbc.2]).trans
        (le_max_left _ _)
    · rw [abs_of_nonneg (by linarith : 0 ≤ f b - f c)] at hbc
      exact (show dist b c ≤ dist a c by linarith [hab.2, hac.1, hbc.2]).trans
        (le_max_right _ _)

theorem ChartOn.aligned_coordinates (hf : ChartOn f s e) (hg : ChartOn g t e) {a b x : α}
    (ha : a ∈ s ∩ t) (hb : b ∈ s ∩ t) (hx : x ∈ s ∩ t)
    (he : 0 ≤ e) (hd : 10 * e < dist a b) (hab : f a < f b ↔ g a < g b) :
    |(f x - f a) - (g x - g a)| ≤ 10 * e := by
  have hfx := hf.bounds ha.1 hx.1
  have hgx := hg.bounds ha.2 hx.2
  by_cases hfar : 4 * e < dist a x
  · have hs : (f a < f b ↔ f a < f x) ↔ (g a < g b ↔ g a < g x) :=
      (hf.same_side ha.1 hb.1 hx.1 (by linarith) hfar).symm.trans
        (hg.same_side ha.2 hb.2 hx.2 (by linarith) hfar)
    have hx' : f a < f x ↔ g a < g x := by tauto
    apply abs_le.mpr
    by_cases h : f a < f x
    · have h' := hx'.mp h
      rw [abs_of_nonpos (sub_nonpos.mpr h.le)] at hfx
      rw [abs_of_nonpos (sub_nonpos.mpr h'.le)] at hgx
      constructor <;> linarith [hfx.1, hfx.2, hgx.1, hgx.2]
    · have h' := not_congr hx' |>.mp h
      rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_gt h))] at hfx
      rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_gt h'))] at hgx
      constructor <;> linarith [hfx.1, hfx.2, hgx.1, hgx.2]
  · rw [abs_sub_comm (f a) (f x)] at hfx
    rw [abs_sub_comm (g a) (g x)] at hgx
    have ht := abs_sub (f x - f a) (g x - g a)
    linarith [hfx.1, hgx.1, le_of_not_gt hfar]

theorem ChartOn.agree_of_agree (hf : ChartOn f s e) (hg : ChartOn g t e) {a b x y : α}
    (ha : a ∈ s ∩ t) (hb : b ∈ s ∩ t) (hx : x ∈ s ∩ t) (hy : y ∈ s ∩ t)
    (he : 0 ≤ e) (hab : 10 * e < dist a b) (hord : f a < f b ↔ g a < g b)
    (hxy : 30 * e < dist x y) : f x < f y ↔ g x < g y := by
  have hxc := abs_le.mp (hf.aligned_coordinates hg ha hb hx he hab hord)
  have hyc := abs_le.mp (hf.aligned_coordinates hg ha hb hy he hab hord)
  have hfd := (hf.bounds hx.1 hy.1).2
  have hgd := (hg.bounds hx.2 hy.2).2
  constructor
  · intro h
    rw [abs_of_nonpos (sub_nonpos.mpr h.le)] at hfd
    linarith [hxc.2, hyc.1]
  · intro h
    rw [abs_of_nonpos (sub_nonpos.mpr h.le)] at hgd
    linarith [hxc.1, hyc.2]

private theorem ChartOn.parent_mono_of_avoids (h : ChartOn f s e)
    {u v x y : α} (hu : u ∈ s) (hv : v ∈ s) (hx : x ∈ s) (hy : y ∈ s)
    {R r : ℝ} (heR : 3 * e < R) (her : 3 * e < r) (huv : f u < f v)
    (hsep : R < dist u v) (hchildren : r < dist x y)
    (hux : dist u x ≤ R) (hvy : dist v y ≤ R) (huy : R < dist u y) :
    f x < f y := by
  have huv' := (h.bounds hu hv).2
  have hux' := (h.bounds hu hx).1
  have hvy' := (h.bounds hv hy).1
  have huy' := (h.bounds hu hy).2
  have hxy' := (h.bounds hx hy).2
  rw [abs_of_nonpos (sub_nonpos.mpr huv.le)] at huv'
  have hy' : f u < f y := by
    by_contra! hle
    rw [abs_of_nonneg (sub_nonneg.mpr hle)] at huy'
    rw [abs_of_nonneg (by linarith : 0 ≤ f v - f y)] at hvy'
    linarith
  rw [abs_of_nonpos (sub_nonpos.mpr hy'.le)] at huy'
  by_contra! hle
  rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hxy'
  rw [abs_of_nonpos (by linarith : f u - f x ≤ 0)] at hux'
  linarith

/-- Local monotonicity of the age-priority parent map, including the strict separation
needed to rule out inversions in the narrow overlap of the two parent balls. -/
theorem ChartOn.parent_mono (h : ChartOn f s e)
    {u v x y : α} (hu : u ∈ s) (hv : v ∈ s) (hx : x ∈ s) (hy : y ∈ s)
    {R r : ℝ} (heR : 3 * e < R) (her : 3 * e < r) (huv : f u < f v)
    (hsep : R < dist u v) (hchildren : r < dist x y)
    (hux : dist u x ≤ R) (hvy : dist v y ≤ R)
    (hpriority : R < dist u y ∨ R < dist v x) : f x < f y := by
  rcases hpriority with h₀ | h₁
  · exact h.parent_mono_of_avoids hu hv hx hy heR her huv hsep hchildren hux hvy h₀
  · have hneg : -f v < -f u := by linarith
    have h' := h.reflect.parent_mono_of_avoids hv hu hy hx heR her hneg
      (by rwa [dist_comm]) (by rwa [dist_comm]) hvy hux h₁
    linarith

theorem ChartOn.single_child_on_side (h : ChartOn f s e) {p x y : α}
    (hp : p ∈ s) (hx : x ∈ s) (hy : y ∈ s) {R r : ℝ}
    (hgap : R - r + 3 * e < r)
    (hpx : r < dist p x ∧ dist p x ≤ R) (hpy : r < dist p y ∧ dist p y ≤ R)
    (hsep : r < dist x y) : ¬ (f p < f x ↔ f p < f y) := by
  have hpx' := h.bounds hp hx
  have hpy' := h.bounds hp hy
  have hxy' := (h.bounds hx hy).2
  intro hside
  by_cases h₀ : f p < f x
  · have h₁ := hside.mp h₀
    rw [abs_of_nonpos (sub_nonpos.mpr h₀.le)] at hpx'
    rw [abs_of_nonpos (sub_nonpos.mpr h₁.le)] at hpy'
    rcases le_total (f x) (f y) with hle | hle
    · rw [abs_of_nonpos (sub_nonpos.mpr hle)] at hxy'
      linarith [hpx'.2, hpy'.1]
    · rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hxy'
      linarith [hpx'.1, hpy'.2]
  · have h₁ := (not_congr hside).mp h₀
    rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_gt h₀))] at hpx'
    rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_gt h₁))] at hpy'
    rcases le_total (f x) (f y) with hle | hle
    · rw [abs_of_nonpos (sub_nonpos.mpr hle)] at hxy'
      linarith [hpx'.1, hpy'.2]
    · rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hxy'
      linarith [hpx'.2, hpy'.1]

def defect (a p x : α) : ℝ := dist a p + dist p x - dist a x

theorem defect_nonneg (a p x : α) : 0 ≤ defect a p x :=
  sub_nonneg.mpr (dist_triangle a p x)

theorem defect_reverse (a p x : α) : defect x p a = defect a p x := by
  simp only [defect, dist_comm x p, dist_comm p a, dist_comm x a, add_comm]

/-- The four-point bound used in the proof of following a passage. -/
theorem ChartOn.backtracking (h : ChartOn f s e) {a u v b : α}
    (ha : a ∈ s) (hu : u ∈ s) (hv : v ∈ s) (hb : b ∈ s)
    (hab : f a ≤ f b) {δ : ℝ} (h₁ : defect a u b ≤ δ) (h₂ : defect u v b ≤ δ) :
    f u - f v ≤ δ + 2 * e := by
  have h₃ := (h.bounds ha hu).1.trans' (by linarith [neg_abs_le (f a - f u)] :
    f u - f a - e ≤ |f a - f u| - e)
  have h₄ := (h.bounds hu hv).1.trans' (by linarith [le_abs_self (f u - f v)] :
    f u - f v - e ≤ |f u - f v| - e)
  have h₅ := (h.bounds hv hb).1.trans' (by linarith [neg_abs_le (f v - f b)] :
    f b - f v - e ≤ |f v - f b| - e)
  have h₆ := (h.bounds ha hb).2
  rw [abs_of_nonpos (sub_nonpos.mpr hab)] at h₆
  unfold defect at h₁ h₂
  linarith

private theorem ChartOn.bit_correct_of_forward (h : ChartOn f s e)
    {a p x : α} (ha : a ∈ s) (hp : p ∈ s) (hx : x ∈ s)
    (hap : f a < f p) (hgap : 3 * e < dist p x) (hs : dist p x ≤ dist a p) :
    dist a p ≤ dist a x ↔ f p < f x := by
  have hap' := h.bounds ha hp
  have hpx' := h.bounds hp hx
  have hax' := h.bounds ha hx
  rw [abs_of_nonpos (sub_nonpos.mpr hap.le)] at hap'
  have he : 0 ≤ e := (abs_nonneg _).trans (h ha ha)
  by_cases hpx : f p < f x
  · rw [abs_of_nonpos (sub_nonpos.mpr hpx.le)] at hpx'
    rw [abs_of_nonpos (by linarith : f a - f x ≤ 0)] at hax'
    simp only [hpx, iff_true]
    linarith [hap'.2, hpx'.2, hax'.1]
  · rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_gt hpx))] at hpx'
    simp only [hpx, iff_false]
    apply not_le_of_gt
    rcases le_total (f a) (f x) with h₀ | h₀
    · rw [abs_of_nonpos (sub_nonpos.mpr h₀)] at hax'
      linarith [hax'.2, hap'.1, hpx'.2]
    · rw [abs_of_nonneg (sub_nonneg.mpr h₀)] at hax'
      linarith [hax'.2, hap'.2, hpx'.1]

theorem ChartOn.bit_correct (h : ChartOn f s e) {a p x : α}
    (ha : a ∈ s) (hp : p ∈ s) (hx : x ∈ s)
    (he : 0 ≤ e) (hgap : 3 * e < dist p x) (hs : dist p x ≤ dist a p) :
    dist a p ≤ dist a x ↔ (f a < f p ↔ f p < f x) := by
  by_cases hap : f a < f p
  · simpa only [hap, true_iff] using h.bit_correct_of_forward ha hp hx hap hgap hs
  · have hpa : f p < f a :=
      lt_of_le_of_ne (le_of_not_gt hap) (h.distinguishes ha hp (by linarith)).symm
    have hpx := h.distinguishes hp hx (by linarith)
    rw [h.reflect.bit_correct_of_forward ha hp hx (neg_lt_neg hpa) hgap hs]
    simp only [hap, false_iff, neg_lt_neg_iff]
    exact ⟨fun h => not_lt_of_gt h, fun h => lt_of_le_of_ne (le_of_not_gt h) hpx.symm⟩

end DeterministicInsertion
