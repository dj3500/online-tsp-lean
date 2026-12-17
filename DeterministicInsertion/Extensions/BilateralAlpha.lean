module

public import DeterministicInsertion.Extensions.Irregular

/-!
# The bilateral flatness numbers of David and Toro (Lemma `lem:alpha`)

For an open ball `B = B(z, s)` of a metric space `Y`, David and Toro measure its bilateral
distance to an interval by
`α(B) = s⁻¹ inf_I (sup_{x,y ∈ B} ||I(x) - I(y)| - d(x,y)| + sup_{u ∈ (-s,s)} dist(u, I(B)))`,
where `I` ranges over all (not necessarily continuous) maps `B → (-s, s)` (David–Schul,
arXiv:1902.04030, Section 1.2.1, following David–Toro). This is `bilateralAlpha z s`.

The main results of this file:
* `bilateralAlpha_le_of_chart`: a chart `g` of the ball with additive error `E`, centered at `z`,
  whose values come within `κ` of every point of `[-(s - μ), s - μ]`, gives
  `α(B(z, s)) ≤ (4E + μ + κ) / s`.
* `bilateralAlpha_le_of_transfer`: the general form of Lemma `lem:alpha`. A closed `1`-Lipschitz
  curve in a space `X`, a map `ι : Y → X` onto points of the curve with additive distortion `δ`,
  such that every point of the curve is within `ρ` of `ι(Y)`: if `ι(z)` is not irregular at level
  `j` and precision `m`, then `α(B(z, s)) ≤ (10 e + 5 δ + 2 ρ) / s` with `e = η_m r_j`.
* `bilateralAlpha_le_of_regular`: Lemma `lem:alpha` as stated in the paper, for a closed
  `1`-Lipschitz curve whose image is `Y` (`ι = id`, `δ = ρ = 0`): `α(B(z, s)) ≤ 15 · 2^{-m} ε`.
-/

@[expose] public section

open Set
open scoped BigOperators Classical ENNReal

namespace DeterministicInsertion.Extension

section Definition

variable {Y : Type*} [PseudoMetricSpace Y]

/-- The distortion `sup_{x,y ∈ B} ||I(x) - I(y)| - d(x,y)|` of a map `I` on the open ball
`B = B(z, s)`, as an element of `[0, ∞]` (so that the supremum is always the true supremum). -/
noncomputable def alphaDistortion (z : Y) (s : ℝ) (I : Y → ℝ) : ℝ≥0∞ :=
  ⨆ x ∈ Metric.ball z s, ⨆ y ∈ Metric.ball z s, ENNReal.ofReal |(|I x - I y|) - dist x y|

/-- The covering defect `sup_{u ∈ (-s, s)} dist(u, I(B))` of a map `I` on the open ball
`B = B(z, s)`, as an element of `[0, ∞]`. Here `dist(u, I(B)) = inf_{y ∈ B} |u - I(y)|` is
`Metric.infEDist`. -/
noncomputable def alphaGap (z : Y) (s : ℝ) (I : Y → ℝ) : ℝ≥0∞ :=
  ⨆ w ∈ Ioo (-s) s, Metric.infEDist w (I '' Metric.ball z s)

/-- **The bilateral flatness number `α(B(z, s))` of David and Toro**, for the open ball
`B = B(z, s) = {y : d(z, y) < s}`, as defined in David–Schul (arXiv:1902.04030, Section 1.2.1):
`α(B) = s⁻¹ inf_I (sup_{x,y ∈ B} ||I(x) - I(y)| - d(x,y)| + sup_{u ∈ (-s,s)} dist(u, I(B)))`,
where `I` ranges over all maps `B → (-s, s)`, not necessarily continuous.

A map `B → (-s, s)` is represented by a function `I : Y → ℝ` with `MapsTo I B (Ioo (-s) s)`; its
values outside `B` play no role. All suprema and the infimum are taken in `[0, ∞]`, so they are
the true suprema and infimum, without conventions for unbounded or empty sets. For `s > 0` the
ball contains `z`, the map `I = 0` is admissible, and `α(B) ≤ 3` (`bilateralAlpha_le_three`). -/
noncomputable def bilateralAlpha (z : Y) (s : ℝ) : ℝ≥0∞ :=
  (⨅ (I : Y → ℝ) (_ : MapsTo I (Metric.ball z s) (Ioo (-s) s)),
    (alphaDistortion z s I + alphaGap z s I)) / ENNReal.ofReal s

/-- Every admissible map `I` gives an upper bound for `α`. -/
theorem bilateralAlpha_le_of_map {z : Y} {s : ℝ} {I : Y → ℝ}
    (hI : MapsTo I (Metric.ball z s) (Ioo (-s) s)) {D G : ℝ}
    (hD : ∀ x ∈ Metric.ball z s, ∀ y ∈ Metric.ball z s, |(|I x - I y|) - dist x y| ≤ D)
    (hG : ∀ w ∈ Ioo (-s) s, ∃ y ∈ Metric.ball z s, |w - I y| ≤ G) (hs : 0 < s) (hD₀ : 0 ≤ D)
    (hG₀ : 0 ≤ G) :
    bilateralAlpha z s ≤ ENNReal.ofReal ((D + G) / s) := by
  have hdist : alphaDistortion z s I ≤ ENNReal.ofReal D :=
    iSup₂_le fun x hx => iSup₂_le fun y hy => ENNReal.ofReal_le_ofReal (hD x hx y hy)
  have hgap : alphaGap z s I ≤ ENNReal.ofReal G := by
    refine iSup₂_le fun w hw => ?_
    obtain ⟨y, hy, hwy⟩ := hG w hw
    refine (Metric.infEDist_le_edist_of_mem (mem_image_of_mem I hy)).trans ?_
    rw [edist_dist, Real.dist_eq]
    exact ENNReal.ofReal_le_ofReal hwy
  rw [ENNReal.ofReal_div_of_pos hs, ENNReal.ofReal_add hD₀ hG₀]
  exact ENNReal.div_le_div_right ((iInf₂_le I hI).trans (add_le_add hdist hgap)) _

/-- The trivial bound `α(B(z, s)) ≤ 3`, from the map `I = 0`: its distortion is
`sup d(x, y) ≤ 2s` and every `u ∈ (-s, s)` is within `s` of `0 = I(z)`. In particular `α` is
finite. -/
theorem bilateralAlpha_le_three (z : Y) {s : ℝ} (hs : 0 < s) : bilateralAlpha z s ≤ 3 := by
  have hz : z ∈ Metric.ball z s := Metric.mem_ball_self hs
  have h := bilateralAlpha_le_of_map (I := fun _ => 0) (z := z) (s := s)
    (fun _ _ => ⟨by linarith, hs⟩) (D := 2 * s) (G := s)
    (fun x hx y hy => by
      have hx' : dist x z < s := hx
      have hy' : dist y z < s := hy
      have ht := dist_triangle x z y
      rw [dist_comm z y] at ht
      rw [sub_self, abs_zero, zero_sub, abs_neg, abs_of_nonneg dist_nonneg]
      linarith)
    (fun w hw => ⟨z, hz, by rw [sub_zero]; exact abs_lt.mpr ⟨hw.1, hw.2⟩ |>.le⟩) hs
    (by linarith) hs.le
  refine h.trans_eq ?_
  rw [show (2 * s + s) / s = 3 by field_simp; ring]
  norm_num

theorem bilateralAlpha_ne_top (z : Y) {s : ℝ} (hs : 0 < s) : bilateralAlpha z s ≠ ⊤ :=
  ne_top_of_le_ne_top (by norm_num) (bilateralAlpha_le_three z hs)

/-- **Sanity check: intervals are flat.** For an open interval of the real line,
`α(B(z, s)) = 0`: the map `I(x) = x - z` is an isometry of `B(z, s)` onto `(-s, s)`. -/
theorem bilateralAlpha_real_eq_zero (z : ℝ) {s : ℝ} (hs : 0 < s) : bilateralAlpha z s = 0 := by
  refine le_antisymm ?_ zero_le
  have h := bilateralAlpha_le_of_map (z := z) (s := s) (I := fun x => x - z) (D := 0) (G := 0)
    (fun x hx => by
      have : |x - z| < s := by simpa [Metric.mem_ball, Real.dist_eq] using hx
      exact ⟨by linarith [neg_abs_le (x - z)], by linarith [le_abs_self (x - z)]⟩)
    (fun x _ y _ => by simp [Real.dist_eq])
    (fun w hw => ⟨z + w, by simpa [Metric.mem_ball, Real.dist_eq, abs_lt] using hw, by simp⟩)
    hs le_rfl le_rfl
  simpa using h

/-- **Large balls are far from intervals** (the remark after Corollary `cor:alpha`). If all
distances between points of the open ball `B(z, s)` are at most `s` (for example, if
`s ≥ diam Y`), then `α(B(z, s)) ≥ 1/2`. Indeed, for every admissible `I` with distortion `ε(I)`
and covering defect `δ(I)`, the set `I(B)` comes within `δ(I)` of points arbitrarily close to
`-s` and to `s`, so it contains points `I(y₁)`, `I(y₂)` at distance almost `2s - 2δ(I)`; but
`|I(y₁) - I(y₂)| ≤ d(y₁, y₂) + ε(I) ≤ s + ε(I)`. Hence `ε(I) + 2δ(I) ≥ s`. In particular `α` is
not identically zero, and some restriction to small balls is necessary in Corollary `cor:alpha`. -/
theorem half_le_bilateralAlpha {z : Y} {s : ℝ} (hs : 0 < s)
    (hdiam : ∀ x ∈ Metric.ball z s, ∀ y ∈ Metric.ball z s, dist x y ≤ s) :
    ENNReal.ofReal (1 / 2) ≤ bilateralAlpha z s := by
  unfold bilateralAlpha
  rw [ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hs).ne')
    (Or.inl ENNReal.ofReal_ne_top), ← ENNReal.ofReal_mul (by norm_num)]
  refine le_iInf₂ fun I hI => ?_
  by_contra! hlt
  have hDt : alphaDistortion z s I ≠ ⊤ := ne_top_of_lt (le_self_add.trans_lt hlt)
  have hGt : alphaGap z s I ≠ ⊤ := ne_top_of_lt (le_add_self.trans_lt hlt)
  have hsum : (alphaDistortion z s I).toReal + (alphaGap z s I).toReal < 1 / 2 * s := by
    rw [← ENNReal.toReal_add hDt hGt]
    exact ENNReal.toReal_lt_of_lt_ofReal hlt
  set d := (alphaDistortion z s I).toReal with hd
  set g := (alphaGap z s I).toReal with hg
  have hd₀ : 0 ≤ d := ENNReal.toReal_nonneg
  have hg₀ : 0 ≤ g := ENNReal.toReal_nonneg
  set θ := (1 / 2 * s - d - g) / 4 with hθ
  have hθ₀ : 0 < θ := by rw [hθ]; linarith
  have hnear (w : ℝ) (hw : w ∈ Ioo (-s) s) : ∃ y ∈ Metric.ball z s, |w - I y| < g + θ := by
    have h₁ : Metric.infEDist w (I '' Metric.ball z s) ≤ alphaGap z s I :=
      le_iSup₂ (f := fun w (_ : w ∈ Ioo (-s) s) => Metric.infEDist w (I '' Metric.ball z s)) w hw
    have h₂ : Metric.infEDist w (I '' Metric.ball z s) < ENNReal.ofReal (g + θ) := by
      refine h₁.trans_lt ?_
      rw [← ENNReal.ofReal_toReal hGt]
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
    obtain ⟨_, ⟨y, hy, rfl⟩, hlt'⟩ := Metric.infEDist_lt_iff.mp h₂
    refine ⟨y, hy, ?_⟩
    rw [edist_lt_ofReal, Real.dist_eq] at hlt'
    exact hlt'
  have hdist (x : Y) (hx : x ∈ Metric.ball z s) (y : Y) (hy : y ∈ Metric.ball z s) :
      |I x - I y| ≤ dist x y + d := by
    have h₁ : ENNReal.ofReal |(|I x - I y|) - dist x y| ≤ alphaDistortion z s I :=
      le_iSup₂_of_le (f := fun x (_ : x ∈ Metric.ball z s) => ⨆ y ∈ Metric.ball z s,
        ENNReal.ofReal |(|I x - I y|) - dist x y|) x hx
        (le_iSup₂_of_le (f := fun y (_ : y ∈ Metric.ball z s) =>
          ENNReal.ofReal |(|I x - I y|) - dist x y|) y hy le_rfl)
    rw [← ENNReal.ofReal_toReal hDt, ENNReal.ofReal_le_ofReal_iff hd₀] at h₁
    linarith [le_abs_self (|I x - I y| - dist x y)]
  obtain ⟨y₁, hy₁, h₁⟩ := hnear (-s + θ) ⟨by linarith, by linarith⟩
  obtain ⟨y₂, hy₂, h₂⟩ := hnear (s - θ) ⟨by linarith, by linarith⟩
  have h₃ := hdist y₂ hy₂ y₁ hy₁
  have h₄ := hdiam y₂ hy₂ y₁ hy₁
  have h₅ := abs_lt.mp h₁
  have h₆ := abs_lt.mp h₂
  have h₇ := le_abs_self (I y₂ - I y₁)
  linarith

/-- **Bilateral flatness from a chart.** Let `s > 0` and `E, μ, κ ≥ 0`. Let `g` be an `E`-chart of
the open ball `B = B(z, s)` with `g(z) = 0`, such that every `w` with `|w| ≤ s - μ` is within `κ`
of `g(y)` for some `y ∈ B`. Then `α(B) ≤ (4E + μ + κ) / s`.

Proof: let `λ = s / (s + E)` and `I = λ g`. For `y ∈ B`, `|g(y)| ≤ d(y, z) + E < s + E`, so `I`
maps `B` into `(-s, s)`. Since `(1 - λ)(s + E) = E`, the distortion of `I` is at most
`(1 - λ) · 2(s + E) + E = 3E`. A point `w ∈ (-s, s)` with `|w| ≤ s - μ` is within `κ` of some
`g(y)`, hence within `(1 - λ)|g(y)| + κ ≤ E + κ` of `I(y)`; every other `w ∈ (-s, s)` is within
`μ` of such a point (or, if `μ > s`, within `s < μ` of `I(z) = 0`). So the covering defect is at
most `μ + E + κ`, and `α(B) ≤ (3E + μ + E + κ) / s`. -/
theorem bilateralAlpha_le_of_chart {z : Y} {s E μ κ : ℝ} (hs : 0 < s) (hE : 0 ≤ E) (hμ : 0 ≤ μ)
    (hκ : 0 ≤ κ) {g : Y → ℝ} (hg : ChartOn g (Metric.ball z s) E) (hg₀ : g z = 0)
    (hcover : ∀ w : ℝ, |w| ≤ s - μ → ∃ y ∈ Metric.ball z s, |g y - w| ≤ κ) :
    bilateralAlpha z s ≤ ENNReal.ofReal ((4 * E + μ + κ) / s) := by
  have hz : z ∈ Metric.ball z s := Metric.mem_ball_self hs
  have hsE : 0 < s + E := by linarith
  set c := s / (s + E) with hc
  have hc₀ : 0 < c := div_pos hs hsE
  have hc₁ : c ≤ 1 := (div_le_one hsE).mpr (by linarith)
  have hcE : (1 - c) * (s + E) = E := by rw [hc]; field_simp; ring
  have hbound {y : Y} (hy : y ∈ Metric.ball z s) : |g y| < s + E := by
    have h := (hg.bounds hy hz).1
    rw [hg₀, sub_zero] at h
    have hy' : dist y z < s := hy
    linarith
  have hlam (y : Y) : |c * g y - g y| = (1 - c) * |g y| := by
    rw [show c * g y - g y = -((1 - c) * g y) by ring, abs_neg, abs_mul,
      abs_of_nonneg (by linarith : 0 ≤ 1 - c)]
  have hlam' {y : Y} (hy : y ∈ Metric.ball z s) : |c * g y - g y| ≤ E := by
    rw [hlam, ← hcE]
    exact mul_le_mul_of_nonneg_left (hbound hy).le (by linarith)
  have hmaps : MapsTo (fun y => c * g y) (Metric.ball z s) (Ioo (-s) s) := by
    intro y hy
    have h := mul_lt_mul_of_pos_left (hbound hy) hc₀
    rw [hc, div_mul_cancel₀ _ hsE.ne'] at h
    rw [mem_Ioo, ← abs_lt, abs_mul, abs_of_pos hc₀]
    exact h
  refine (bilateralAlpha_le_of_map hmaps (D := 3 * E) (G := μ + E + κ) ?_ ?_ hs (by linarith)
    (by linarith)).trans_eq (by ring_nf)
  · intro x hx y hy
    have hxy := abs_le.mp (hg hx hy)
    have hdiff : |(|c * g x - c * g y|) - (|g x - g y|)| ≤ (1 - c) * (|g x| + |g y|) := by
      rw [← mul_sub, abs_mul, abs_of_pos hc₀]
      have h₁ : |g x - g y| ≤ |g x| + |g y| := abs_sub _ _
      rw [show c * |g x - g y| - |g x - g y| = -((1 - c) * |g x - g y|) by ring, abs_neg,
        abs_of_nonneg (mul_nonneg (by linarith) (abs_nonneg _))]
      exact mul_le_mul_of_nonneg_left h₁ (by linarith)
    have hsum : (1 - c) * (|g x| + |g y|) ≤ 2 * E := by
      have := mul_le_mul_of_nonneg_left (add_le_add (hbound hx).le (hbound hy).le)
        (show 0 ≤ 1 - c by linarith)
      linarith
    have h₂ := abs_le.mp hdiff
    apply abs_le.mpr
    constructor <;> linarith [h₂.1, h₂.2, hxy.1, hxy.2]
  · intro w hw
    have hw' : |w| < s := abs_lt.mpr ⟨hw.1, hw.2⟩
    by_cases hin : |w| ≤ s - μ
    · obtain ⟨y, hy, hgy⟩ := hcover w hin
      refine ⟨y, hy, ?_⟩
      have := hlam' hy
      calc |w - c * g y| ≤ |g y - w| + |c * g y - g y| := by
            rw [abs_sub_comm w]
            exact (abs_sub_le _ _ _).trans_eq (by rw [abs_sub_comm (c * g y)]; ring)
        _ ≤ μ + E + κ := by linarith
    · by_cases hsμ : 0 ≤ s - μ
      · set w' := if 0 ≤ w then s - μ else -(s - μ) with hw'def
        have hw'abs : |w'| = s - μ := by
          rw [hw'def]; split_ifs
          · exact abs_of_nonneg hsμ
          · rw [abs_neg]; exact abs_of_nonneg hsμ
        have hww' : |w - w'| ≤ μ := by
          rw [hw'def]
          split_ifs with h
          · rw [abs_of_nonneg h] at hin hw'
            rw [abs_of_nonneg (by linarith)]
            linarith
          · rw [abs_of_neg (lt_of_not_ge h)] at hin hw'
            rw [abs_of_nonpos (by linarith)]
            linarith
        obtain ⟨y, hy, hgy⟩ := hcover w' hw'abs.le
        refine ⟨y, hy, ?_⟩
        have := hlam' hy
        calc |w - c * g y| ≤ |w - w'| + |g y - w'| + |c * g y - g y| := by
              have h₁ := abs_sub_le w w' (c * g y)
              have h₂ := abs_sub_le w' (g y) (c * g y)
              rw [abs_sub_comm w' (g y), abs_sub_comm (g y) (c * g y)] at h₂
              rw [abs_sub_comm w' (c * g y)] at h₁
              linarith [abs_sub_comm (c * g y) w']
          _ ≤ μ + κ + E := by linarith
          _ = μ + E + κ := by ring
      · refine ⟨z, hz, ?_⟩
        rw [hg₀, mul_zero, sub_zero]
        linarith

end Definition

section Curve

variable {β : Type*} [PseudoMetricSpace β]

/-- **Values along a straight arc in a chart** (as in the proof of Lemma `lem:arc-in-chart`(b)).
Let `γ|[a,b]` be a continuous `δ`-straight arc whose image lies in `S`, let `f` be an `e`-chart of
`S` with `f(γ_a) ≤ f(γ_b)`, and let `c` be a real number with
`f(γ_a) + δ + 3e < c ≤ f(γ_a) + d(γ_a, γ_b)`. Then `|f(γ_t) - c| ≤ e` for some `t ∈ [a, b]`.

Proof: by the intermediate value theorem, the continuous function `t ↦ d(γ_a, γ_t)` takes the
value `τ = c - f(γ_a) > δ + 3e` at some `t ∈ [a, b]`. Then `f(γ_t) ≥ f(γ_a)`: otherwise the arc
would backtrack (`DefectOn.backtracking`, Lemma `lem:arc-in-chart`(a)) and
`τ ≤ f(γ_a) - f(γ_t) + e ≤ δ + 3e`. Hence `f(γ_t) - f(γ_a)` is within `e` of `τ`. -/
theorem DefectOn.near_value {γ : ℝ → β} {f : β → ℝ} {a b δ e : ℝ} {S : Set β}
    (hγ : ContinuousOn γ (Icc a b)) (hab : a ≤ b) (hd : DefectOn γ a b δ)
    (hf : ChartOn f S e) (hmem : ∀ t ∈ Icc a b, γ t ∈ S) (hord : f (γ a) ≤ f (γ b))
    {c : ℝ} (hl : f (γ a) + δ + 3 * e < c) (hr : c ≤ f (γ a) + dist (γ a) (γ b)) :
    ∃ t ∈ Icc a b, |f (γ t) - c| ≤ e := by
  have ha := hmem a (left_mem_Icc.mpr hab)
  have hδ : 0 ≤ δ := (defect_nonneg _ _ _).trans (hd le_rfl le_rfl le_rfl hab)
  have he : 0 ≤ e := (abs_nonneg _).trans (hf ha ha)
  let d := fun t => dist (γ a) (γ t)
  have hcont : ContinuousOn d (Icc a b) :=
    ((continuous_const : Continuous (fun _ : β => γ a)).dist continuous_id).comp_continuousOn hγ
  have hin : c - f (γ a) ∈ Icc (d a) (d b) := by
    constructor
    · change dist (γ a) (γ a) ≤ _
      rw [dist_self]
      linarith
    · change _ ≤ dist (γ a) (γ b)
      linarith
  obtain ⟨t, ht, heq⟩ := intermediate_value_Icc hab hcont hin
  have hat := hf.bounds ha (hmem t ht)
  change dist (γ a) (γ t) = _ at heq
  rw [heq] at hat
  have hforward : f (γ a) ≤ f (γ t) := by
    by_contra! hn
    rw [abs_of_nonneg (sub_nonneg.mpr hn.le)] at hat
    have hback := hd.backtracking hf hmem hord le_rfl ht.1 ht.2
    linarith [hat.2]
  rw [abs_of_nonpos (sub_nonpos.mpr hforward)] at hat
  exact ⟨t, ht, abs_le.mpr ⟨by linarith [hat.2], by linarith [hat.1]⟩⟩

/-- A chart shifted by a constant is a chart with the same error. -/
theorem ChartOn.sub_const {f : β → ℝ} {S : Set β} {e : ℝ} (hf : ChartOn f S e) (c : ℝ) :
    ChartOn (fun x => f x - c) S e := by
  intro x hx y hy
  simpa only [sub_sub_sub_cancel_right] using hf hx hy

/-- **A centered, oriented chart along a passage (the first half of the proof of Lemma
`lem:alpha`).** Let `p` be a point of the closed `1`-Lipschitz curve of `F` that is not irregular
at level `j` and precision `m`, and write `R = r_j`, `e = η_m r_j`. Then there are a passage
`γ|[a,b]` through `B(p, 8R)` that contains `p` (Lemma `lem:passages`(a), using (R1)), and an
`e`-chart `g` of `Dom_j(p)` (by (R3)) with `g(p) = 0`, such that the passage is
`(e/100)`-straight (by (R2)), lies in `Dom_j(p)`, and the values `g(γ_t)`, `t ∈ [a, b]`, come within
`e` of every point of `[-R, R]`.

For the last claim, orient `g` so that `g(γ_a) ≤ g(γ_b)`. Then `g(γ_a) ≤ -8R + e` and
`g(γ_b) ≥ 8R - e` (`BallPassage.endpoint_coordinates`, Lemma `lem:centered-passage`(a)), and
`DefectOn.near_value` applies to every `c ∈ [-R, R]`, since `g(γ_a) + e/100 + 3e < -R` and
`g(γ_a) + d(γ_a, γ_b) ≥ g(γ_b) - e ≥ 8R - 2e ≥ R`. -/
theorem exists_centered_passage_chart (F : TourFrame β) {p : β}
    (hp : p ∈ F.walk '' Icc 0 F.length) {m : ℕ} {j : ℤ} (hreg : ¬ Irregular F m j p) :
    ∃ g : β → ℝ, ∃ a b : ℝ, 0 ≤ a ∧ a ≤ b ∧ b ≤ F.length ∧
      ChartOn g (F.domain p j) (precision m * scale j) ∧ g p = 0 ∧
      (∀ t ∈ Icc a b, dist p (F.walk t) ≤ 8 * scale j) ∧
      (∀ t ∈ Icc a b, F.walk t ∈ F.domain p j) ∧
      ∀ c : ℝ, |c| ≤ scale j → ∃ t ∈ Icc a b, |g (F.walk t) - c| ≤ precision m * scale j := by
  simp only [Irregular, ChartFailure, not_or, not_le, not_not] at hreg
  obtain ⟨hfar, hstraight, f, hf⟩ := hreg
  set R := scale j with hR
  set e := precision m * R with he
  have hR₀ : 0 < R := scale_pos j
  have he₀ : 0 < e := mul_pos (precision_pos m) hR₀
  have heR : e ≤ R / 100000000 := by
    have h : precision m ≤ 1 / 100000000 := by
      unfold precision
      exact (div_le_self ε_pos.le (one_le_pow₀ (by norm_num))).trans_eq (by norm_num [ε])
    have := mul_le_mul_of_nonneg_right h hR₀.le
    rw [he]
    linarith
  obtain ⟨t₀, ht₀, hpt₀⟩ := hp
  have hfar' : 8 * R ≤ dist p (F.walk 0) := by linarith
  obtain ⟨a, b, ha, hat₀, ht₀b, hb, hpass⟩ :=
    exists_ballPassage F.continuous (p := p) (R := 8 * R) ht₀.1 ht₀.2 hfar'
      (by rw [← F.closed]; exact hfar') (by rw [hpt₀, dist_self]; linarith)
  have hinside (t : ℝ) (ht : t ∈ Icc a b) : dist p (F.walk t) ≤ 8 * R := hpass.inside ht
  have hdef : DefectOn F.walk a b (e / 100) :=
    hstraight a b ha hb hpass.ordered (fun t ht => (hinside t ht).trans (by linarith))
  have hmem (t : ℝ) (ht : t ∈ Icc a b) : F.walk t ∈ F.domain p j :=
    F.in_domain ⟨t, ⟨ha.trans ht.1, ht.2.trans hb⟩, rfl⟩ ((hinside t ht).trans (by linarith))
  have hpD : p ∈ F.domain p j := F.in_domain ⟨t₀, ht₀, hpt₀⟩ (by rw [dist_self]; linarith)
  have hf₀ := ChartOn.sub_const hf (f p)
  obtain ⟨g, hg, hg₀, hord⟩ : ∃ g : β → ℝ, ChartOn g (F.domain p j) e ∧ g p = 0 ∧
      g (F.walk a) ≤ g (F.walk b) := by
    by_cases h : f (F.walk a) - f p ≤ f (F.walk b) - f p
    · exact ⟨_, hf₀, sub_self _, h⟩
    · exact ⟨_, hf₀.reflect, by simp, by simp only [neg_le_neg_iff]; linarith⟩
  have hend := hpass.endpoint_coordinates hg hmem hpD hg₀ hdef hord (m := t₀) ⟨hat₀, ht₀b⟩
    (by rw [hpt₀, dist_self]; linarith) (by linarith)
  refine ⟨g, a, b, ha, hpass.ordered, hb, hg, hg₀, hinside, hmem, fun c hc => ?_⟩
  have hab := (hg.bounds (hmem a (left_mem_Icc.mpr hpass.ordered))
    (hmem b (right_mem_Icc.mpr hpass.ordered))).1
  rw [abs_of_nonpos (sub_nonpos.mpr hord)] at hab
  have hc' := abs_le.mp hc
  exact DefectOn.near_value F.continuous.continuousOn hpass.ordered hdef hg hmem hord
    (by linarith [hend.1]) (by linarith [hend.2])

/-- **Lemma `lem:alpha`, general form (bilateral flatness at regular sites).** Let `F` be a closed
`1`-Lipschitz curve `γ : [0, L] → X` (with the notions of Section `sec:exceptional`), let `Y` be a
metric space, and let `ι : Y → X` be a map, not necessarily continuous, such that
* `|d(ι x, ι y) - d(x, y)| ≤ δ` for all `x, y ∈ Y`,
* every point `ι y` lies on the curve, and
* every point of the curve is within `ρ` of some point `ι y`.
Let `z ∈ Y`, `m ≥ 0`, `s > 0`, and let `j` be a level with `s ≤ r_j`, `δ ≤ r_j`, `ρ ≤ r_j`. If
`ι(z)` is not irregular at level `j` and precision `m`, then, with `e = η_m r_j`,
`α(B(z, s)) ≤ (10 e + 5 δ + 2 ρ) / s`.

Proof: take the centered chart `g` and the passage of `exists_centered_passage_chart` for
`p = ι(z)`, and let `G = g ∘ ι`. For `y ∈ B(z, s)` we have `d(ι y, p) < s + δ ≤ 256 r_j`, so
`ι y ∈ Dom_j(p)`, and `G` is an `(e + δ)`-chart of `B(z, s)` with `G(z) = 0`. Let
`|w| ≤ s - (4e + ρ + δ)`. Some `g(γ_t)` is within `e` of `w`, and some `ι y` is within `ρ` of
`γ_t`; then `ι y ∈ Dom_j(p)`, so `|G(y) - w| ≤ (ρ + e) + e`, and
`d(y, z) ≤ d(ι y, p) + δ ≤ |G(y)| + e + δ ≤ |w| + 3e + ρ + δ < s`. Now
`bilateralAlpha_le_of_chart` with `E = e + δ`, `μ = 4e + ρ + δ`, and `κ = 2e + ρ` gives the
bound. -/
theorem bilateralAlpha_le_of_transfer (F : TourFrame β) {Y : Type*} [PseudoMetricSpace Y]
    (ι : Y → β) {δ ρ : ℝ} (hδ : 0 ≤ δ) (hρ : 0 ≤ ρ)
    (hdist : ∀ x y, |dist (ι x) (ι y) - dist x y| ≤ δ)
    (hon : ∀ y, ι y ∈ F.walk '' Icc 0 F.length)
    (hnear : ∀ t ∈ Icc 0 F.length, ∃ y, dist (F.walk t) (ι y) ≤ ρ)
    {z : Y} {s : ℝ} {m : ℕ} {j : ℤ} (hs : 0 < s) (hsj : s ≤ scale j)
    (hδj : δ ≤ scale j) (hρj : ρ ≤ scale j) (hreg : ¬ Irregular F m j (ι z)) :
    bilateralAlpha z s ≤
      ENNReal.ofReal ((10 * (precision m * scale j) + 5 * δ + 2 * ρ) / s) := by
  obtain ⟨g, a, b, ha, _, hb, hg, hg₀, hinside, hmem, hval⟩ :=
    exists_centered_passage_chart F (hon z) hreg
  set R := scale j with hR
  set e := precision m * R with he
  set p := ι z with hp
  have he₀ : 0 < e := mul_pos (precision_pos m) (scale_pos j)
  have hpD : p ∈ F.domain p j := F.in_domain (hon z) (by rw [dist_self]; linarith [scale_pos j])
  have hιD (y : Y) (hy : y ∈ Metric.ball z s) : ι y ∈ F.domain p j := by
    refine F.in_domain (hon y) ?_
    have h₁ := (abs_le.mp (hdist z y)).2
    have h₂ : dist z y < s := by rw [dist_comm]; exact hy
    linarith
  have hG : ChartOn (fun y => g (ι y)) (Metric.ball z s) (e + δ) := by
    intro x hx y hy
    have h₁ := abs_le.mp (hg (hιD x hx) (hιD y hy))
    have h₂ := abs_le.mp (hdist x y)
    exact abs_le.mpr ⟨by linarith [h₁.1, h₂.2], by linarith [h₁.2, h₂.1]⟩
  refine (bilateralAlpha_le_of_chart hs (by linarith) (μ := 4 * e + ρ + δ) (κ := 2 * e + ρ)
    (by linarith) (by linarith) hG (by simpa only using hg₀) ?_).trans_eq (by ring_nf)
  intro w hw
  have hws : |w| ≤ R := by linarith
  obtain ⟨t, ht, hgt⟩ := hval w hws
  obtain ⟨y, hy⟩ := hnear t ⟨ha.trans ht.1, ht.2.trans hb⟩
  have hyD : ι y ∈ F.domain p j := by
    refine F.in_domain (hon y) ?_
    have := dist_triangle p (F.walk t) (ι y)
    linarith [hinside t ht]
  have h₁ := (hg.bounds (hmem t ht) hyD).1
  have h₂ := (hg.bounds hyD hpD).2
  rw [hg₀, sub_zero] at h₂
  have hGy : |g (ι y) - w| ≤ 2 * e + ρ := by
    have := abs_sub_le (g (ι y)) (g (F.walk t)) w
    rw [abs_sub_comm (g (ι y)) (g (F.walk t))] at this
    linarith
  refine ⟨y, ?_, hGy⟩
  have h₃ := (abs_le.mp (hdist y z)).1
  have h₄ : |g (ι y)| ≤ |w| + (2 * e + ρ) := by
    have := abs_sub_abs_le_abs_sub (g (ι y)) w
    linarith
  change dist y z < s
  linarith

/-- **Lemma `lem:alpha` (bilateral flatness at regular sites), as stated in the paper.** Let
`γ : [0, L] → Y` be a closed `1`-Lipschitz curve whose image is all of `Y` (a `TourFrame Y` with
`F.walk '' [0, L] = univ`; its sites play no role). Let `z ∈ Y`, `m ≥ 0`, `s > 0`, and let `j` be a
level with `s ≤ r_j ≤ (3/2) s`. If `z` is not irregular at level `j` and precision `m`, then
`α(B(z, s)) ≤ 15 · 2^{-m} ε`.

This is `bilateralAlpha_le_of_transfer` with `ι = id` and `δ = ρ = 0`, together with
`10 η_m r_j / s ≤ 15 η_m`. -/
theorem bilateralAlpha_le_of_regular {Y : Type*} [PseudoMetricSpace Y] (F : TourFrame Y)
    (hF : F.walk '' Icc 0 F.length = univ) {z : Y} {s : ℝ} {m : ℕ} {j : ℤ} (hs : 0 < s)
    (hsj : s ≤ scale j) (hjs : scale j ≤ (3 / 2) * s) (hreg : ¬ Irregular F m j z) :
    bilateralAlpha z s ≤ ENNReal.ofReal (15 * precision m) := by
  have h := bilateralAlpha_le_of_transfer F id le_rfl le_rfl (by simp)
    (fun y => hF ▸ mem_univ y) (fun t _ => ⟨F.walk t, by simp⟩) hs hsj (scale_pos j).le
    (scale_pos j).le hreg
  refine h.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [div_le_iff₀ hs]
  have := mul_le_mul_of_nonneg_left hjs (precision_pos m).le
  nlinarith [precision_pos m]

end Curve

end DeterministicInsertion.Extension
