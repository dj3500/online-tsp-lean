module

public import DeterministicInsertion.Charts
public import Mathlib.Analysis.Normed.Lp.lpSpace

/-! # Charts and geodesics in `ℓ∞`

Geodesics of `ℓ∞` and the `β`-numbers of nets of David and Schul, and the geometric fact behind
the corollary on nets in `ℓ∞`: if a finite set `N ⊆ ℓ∞` has an `e`-chart, then all points of `N`
lie within distance `2e` (up to an arbitrarily small slack) of a single geodesic. The geodesic is
built coordinatewise. One coordinate in which two extreme points of the chart are almost as far
apart as in `ℓ∞` follows the chart exactly, and every other coordinate is a `1`-Lipschitz lower
envelope (a McShane extension) of the values of that coordinate on `N`. -/

@[expose] public section

open Set
open scoped lp ENNReal

namespace DeterministicInsertion.Extension

/-! ### Coordinates of `ℓ∞` -/

/-- A coordinate never changes by more than the `ℓ∞` distance. -/
theorem abs_coord_sub_le (u v : ℓ^∞(ℕ, ℝ)) (m : ℕ) : |u m - v m| ≤ dist u v := by
  have h := lp.norm_apply_le_norm ENNReal.top_ne_zero (u - v) m
  rwa [lp.coeFn_sub, Pi.sub_apply, Real.norm_eq_abs, ← dist_eq_norm] at h

/-- The `ℓ∞` distance is the supremum of the coordinate differences, so some coordinate comes
within any `δ > 0` of it (the supremum need not be attained). -/
theorem exists_coord_sub_gt (u v : ℓ^∞(ℕ, ℝ)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ m, dist u v - δ < |u m - v m| := by
  have h : dist u v - δ < ⨆ m, ‖(u - v) m‖ := by
    rw [← lp.norm_eq_ciSup, ← dist_eq_norm]
    linarith
  obtain ⟨m, hm⟩ := exists_lt_of_lt_ciSup h
  exact ⟨m, by rwa [lp.coeFn_sub, Pi.sub_apply, Real.norm_eq_abs] at hm⟩

/-- Two points of `ℓ∞` whose coordinates all differ by at most `C ≥ 0` are within distance `C`. -/
theorem dist_le_of_coord_le {u v : ℓ^∞(ℕ, ℝ)} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ m, |u m - v m| ≤ C) : dist u v ≤ C := by
  rw [dist_eq_norm]
  refine lp.norm_le_of_forall_le hC fun m => ?_
  rw [lp.coeFn_sub, Pi.sub_apply, Real.norm_eq_abs]
  exact h m

/-! ### Geodesics and `β`-numbers of nets -/

/-- A *geodesic* of `ℓ∞` in the sense of David and Schul (Section 1.2.2 of their paper): the image
of an isometric map from a closed bounded interval `[a, b]` of the real line, `a ≤ b`, into `ℓ∞`.
Points (`a = b`) are allowed. Admitting also unbounded intervals would enlarge the family of
geodesics and could only decrease the `β`-numbers `netBeta`, so upper bounds for them remain
true in that reading. -/
def IsGeodesic (L : Set ℓ^∞(ℕ, ℝ)) : Prop :=
  ∃ a b : ℝ, a ≤ b ∧ ∃ g : Icc a b → ℓ^∞(ℕ, ℝ), Isometry g ∧ range g = L

/-- Every point is a (degenerate) geodesic. -/
theorem isGeodesic_singleton (x : ℓ^∞(ℕ, ℝ)) : IsGeodesic {x} := by
  refine ⟨0, 0, le_rfl, fun _ => x, Isometry.of_dist_eq fun s t => ?_, range_const⟩
  have hs : (s : ℝ) = 0 := le_antisymm s.2.2 s.2.1
  have ht : (t : ℝ) = 0 := le_antisymm t.2.2 t.2.1
  rw [dist_self, Subtype.dist_eq, hs, ht, dist_self]

/-- The `β`-number `β^net_{ℓ∞}(B)` of David and Schul for nets in `ℓ∞` (Section 1.2.2 of their
paper), for the closed ball `B = B(x, A 2^(-n))` of scale `n` and the net `X (n + 1)` of the next
scale: `β^net(B) · A 2^(-n) = inf_L sup_{y ∈ X (n + 1) ∩ B} dist(y, L)`, where `L` ranges over all
geodesics of `ℓ∞` (`IsGeodesic`) and `dist(y, L)` is the distance from `y` to the nonempty set
`L`. The supremum over the empty set is `0` (`Real.iSup_of_isEmpty`). Otherwise the suprema are
suprema of sets that are bounded above, since `dist(y, L) ≤ A 2^(-n) + dist(x, L)` for `y ∈ B`,
and the infimum is the infimum of a nonempty set of nonnegative reals, so `ℝ`'s conventions for
unbounded or empty sets play no other role. -/
noncomputable def netBeta (X : ℤ → Set ℓ^∞(ℕ, ℝ)) (A : ℝ) (n : ℤ) (x : ℓ^∞(ℕ, ℝ)) : ℝ :=
  (⨅ L : {L : Set ℓ^∞(ℕ, ℝ) // IsGeodesic L},
      ⨆ y : ↥(X (n + 1) ∩ Metric.closedBall x (A * (2 : ℝ) ^ (-n))),
        Metric.infDist (y : ℓ^∞(ℕ, ℝ)) L.1) / (A * (2 : ℝ) ^ (-n))

theorem netBeta_nonneg (X : ℤ → Set ℓ^∞(ℕ, ℝ)) {A : ℝ} (n : ℤ) (x : ℓ^∞(ℕ, ℝ))
    (hs : 0 ≤ A * (2 : ℝ) ^ (-n)) : 0 ≤ netBeta X A n x :=
  div_nonneg (Real.iInf_nonneg fun _ => Real.iSup_nonneg fun _ => Metric.infDist_nonneg) hs

/-- Upper bounds for `β^net`: if for every `δ > 0` some geodesic passes within `c + δ` of all
points of `X (n + 1) ∩ B`, then `β^net(B) · A 2^(-n) ≤ c`. -/
theorem netBeta_mul_le {X : ℤ → Set ℓ^∞(ℕ, ℝ)} {A : ℝ} {n : ℤ} {x : ℓ^∞(ℕ, ℝ)}
    (hs : 0 < A * (2 : ℝ) ^ (-n)) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ δ > 0, ∃ L, IsGeodesic L ∧
      ∀ y ∈ X (n + 1) ∩ Metric.closedBall x (A * (2 : ℝ) ^ (-n)), Metric.infDist y L ≤ c + δ) :
    netBeta X A n x * (A * (2 : ℝ) ^ (-n)) ≤ c := by
  rw [netBeta, div_mul_cancel₀ _ hs.ne']
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  obtain ⟨L, hL, hy⟩ := h δ hδ
  have hb : BddBelow (range fun L : {L : Set ℓ^∞(ℕ, ℝ) // IsGeodesic L} =>
      ⨆ y : ↥(X (n + 1) ∩ Metric.closedBall x (A * (2 : ℝ) ^ (-n))),
        Metric.infDist (y : ℓ^∞(ℕ, ℝ)) L.1) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨L, rfl⟩
    exact Real.iSup_nonneg fun _ => Metric.infDist_nonneg
  exact (ciInf_le hb ⟨L, hL⟩).trans
    (Real.iSup_le (fun y => hy y y.2) (by linarith))

/-- `β^net(B) ≤ 1`: all points of `B` are within its radius of its center, which is a geodesic. -/
theorem netBeta_le_one (X : ℤ → Set ℓ^∞(ℕ, ℝ)) {A : ℝ} (n : ℤ) (x : ℓ^∞(ℕ, ℝ))
    (hs : 0 < A * (2 : ℝ) ^ (-n)) : netBeta X A n x ≤ 1 := by
  have h := netBeta_mul_le (X := X) (x := x) hs hs.le fun δ hδ =>
    ⟨{x}, isGeodesic_singleton x, fun y hy => by
      rw [Metric.infDist_singleton]
      linarith [Metric.mem_closedBall.mp hy.2]⟩
  rwa [mul_le_iff_le_one_left hs] at h

/-! ### The geodesic of a chart -/

section Envelope

variable {N : Finset ℓ^∞(ℕ, ℝ)} (hN : N.Nonempty) {f : ℓ^∞(ℕ, ℝ) → ℝ} {e : ℝ}

/-- The lower envelope `t ↦ min_{y ∈ N} (y m + |t - f y|)` of coordinate `m` along a chart `f`
of the finite set `N`: the largest `1`-Lipschitz function of `t` that is at most `y m` at
`t = f y` for all `y ∈ N` (a McShane extension). -/
noncomputable def envelope (f : ℓ^∞(ℕ, ℝ) → ℝ) (m : ℕ) (t : ℝ) : ℝ :=
  N.inf' hN fun y => y m + |t - f y|

theorem envelope_le (m : ℕ) (t : ℝ) {y : ℓ^∞(ℕ, ℝ)} (hy : y ∈ N) :
    envelope hN f m t ≤ y m + |t - f y| :=
  Finset.inf'_le (fun y => y m + |t - f y|) hy

/-- The envelope is `1`-Lipschitz. -/
theorem envelope_lipschitz (m : ℕ) (s t : ℝ) :
    |envelope hN f m s - envelope hN f m t| ≤ |s - t| := by
  have key (s t : ℝ) : envelope hN f m s ≤ envelope hN f m t + |s - t| := by
    obtain ⟨y, hy, he⟩ := Finset.exists_mem_eq_inf' hN (fun y => y m + |t - f y|)
    have he' : envelope hN f m t = y m + |t - f y| := he
    have h₁ := envelope_le hN (f := f) m s hy
    have h₂ := abs_sub_le s t (f y)
    linarith
  rw [abs_le]
  constructor
  · have h := key t s
    rw [abs_sub_comm] at h
    linarith
  · linarith [key s t]

/-- At the chart value of a point `x ∈ N`, the envelope of coordinate `m` lies between
`x m - e` and `x m`, if `f` is an `e`-chart of `N`. -/
theorem envelope_mem_Icc (hf : ChartOn f N e) (m : ℕ) {x : ℓ^∞(ℕ, ℝ)} (hx : x ∈ N) :
    x m - e ≤ envelope hN f m (f x) ∧ envelope hN f m (f x) ≤ x m := by
  refine ⟨?_, by simpa using envelope_le hN (f := f) m (f x) hx⟩
  obtain ⟨y, hy, he⟩ := Finset.exists_mem_eq_inf' hN (fun y => y m + |f x - f y|)
  have he' : envelope hN f m (f x) = y m + |f x - f y| := he
  have h₁ := (hf.bounds hx hy).2
  have h₂ := abs_coord_sub_le x y m
  have h₃ := le_abs_self (x m - y m)
  linarith

/-- For fixed `t`, the envelopes of all coordinates are bounded by the same number. -/
theorem abs_envelope_le (m : ℕ) (t : ℝ) :
    |envelope hN f m t| ≤ ∑ y ∈ N, (‖y‖ + |t - f y|) := by
  have hc {y : ℓ^∞(ℕ, ℝ)} (hy : y ∈ N) : |y m| ≤ ‖y‖ := by
    simpa only [Real.norm_eq_abs] using lp.norm_apply_le_norm ENNReal.top_ne_zero y m
  have hs {y : ℓ^∞(ℕ, ℝ)} (hy : y ∈ N) : ‖y‖ + |t - f y| ≤ ∑ y ∈ N, (‖y‖ + |t - f y|) :=
    Finset.single_le_sum (f := fun y => ‖y‖ + |t - f y|)
      (fun _ _ => add_nonneg (norm_nonneg _) (abs_nonneg _)) hy
  obtain ⟨y, hy, he⟩ := Finset.exists_mem_eq_inf' hN (fun y => y m + |t - f y|)
  obtain ⟨z, hz⟩ := id hN
  have h₁ := envelope_le hN (f := f) m t hz
  have hy' := abs_le.mp (hc hy)
  have hz' := abs_le.mp (hc hz)
  have he' : envelope hN f m t = y m + |t - f y| := he
  rw [abs_le]
  constructor
  · linarith [hs hy, abs_nonneg (t - f y)]
  · linarith [hs hz]

/-- The curve of a chart: coordinate `m₀` is `a m₀ + σ (t - f a)`, and every other coordinate
`m` is the envelope of coordinate `m`, raised by `e / 2`. It is a bounded sequence for every
`t`. -/
noncomputable def chartCurve (f : ℓ^∞(ℕ, ℝ) → ℝ) (e : ℝ) (m₀ : ℕ) (σ : ℝ) (a : ℓ^∞(ℕ, ℝ))
    (t : ℝ) : ℓ^∞(ℕ, ℝ) :=
  ⟨fun m => if m = m₀ then a m₀ + σ * (t - f a) else envelope hN f m t + e / 2, by
    refine memℓp_infty ⟨‖a‖ + |σ| * |t - f a| + ∑ y ∈ N, (‖y‖ + |t - f y|) + |e| / 2, ?_⟩
    rintro _ ⟨m, rfl⟩
    have ha := lp.norm_apply_le_norm ENNReal.top_ne_zero a m₀
    rw [Real.norm_eq_abs] at ha
    have hσ : |σ * (t - f a)| = |σ| * |t - f a| := abs_mul _ _
    have hS : 0 ≤ ∑ y ∈ N, (‖y‖ + |t - f y|) :=
      Finset.sum_nonneg fun _ _ => add_nonneg (norm_nonneg _) (abs_nonneg _)
    have he : |e / 2| = |e| / 2 := by rw [abs_div, abs_two]
    dsimp only
    rw [Real.norm_eq_abs]
    split_ifs
    · linarith [abs_add_le (a m₀) (σ * (t - f a)), abs_nonneg e]
    · linarith [abs_add_le (envelope hN f m t) (e / 2), abs_envelope_le hN (f := f) m t,
        norm_nonneg a, mul_nonneg (abs_nonneg σ) (abs_nonneg (t - f a))]⟩

theorem chartCurve_apply (m₀ : ℕ) (σ : ℝ) (a : ℓ^∞(ℕ, ℝ)) (t : ℝ) (m : ℕ) :
    chartCurve hN f e m₀ σ a t m =
      if m = m₀ then a m₀ + σ * (t - f a) else envelope hN f m t + e / 2 := rfl

/-- For `σ = ±1`, the curve of a chart is an isometric embedding of the real line: the
coordinate `m₀` moves at unit speed, and the other coordinates are `1`-Lipschitz. -/
theorem dist_chartCurve {σ : ℝ} (hσ : |σ| = 1) (m₀ : ℕ) (a : ℓ^∞(ℕ, ℝ)) (s t : ℝ) :
    dist (chartCurve hN f e m₀ σ a s) (chartCurve hN f e m₀ σ a t) = |s - t| := by
  have h₀ : |chartCurve hN f e m₀ σ a s m₀ - chartCurve hN f e m₀ σ a t m₀| = |s - t| := by
    rw [chartCurve_apply, chartCurve_apply, ite_eq_left rfl, ite_eq_left rfl,
      show a m₀ + σ * (s - f a) - (a m₀ + σ * (t - f a)) = σ * (s - t) by ring, abs_mul, hσ,
      one_mul]
  refine le_antisymm (dist_le_of_coord_le (abs_nonneg _) fun m => ?_)
    (h₀ ▸ abs_coord_sub_le _ _ m₀)
  by_cases hm : m = m₀
  · subst hm
    exact h₀.le
  · rw [chartCurve_apply, chartCurve_apply, ite_eq_right hm, ite_eq_right hm,
      show envelope hN f m s + e / 2 - (envelope hN f m t + e / 2) =
        envelope hN f m s - envelope hN f m t by ring]
    exact envelope_lipschitz hN m s t

/-- The key estimate in the long coordinate. Let `a, b ∈ N` minimize and maximize the
`e`-chart `f` on `N`, and let `m₀` be a coordinate with `σ (b m₀ - a m₀) > ‖a - b‖ - δ` for a sign
`σ = ±1`. Then every `x ∈ N` satisfies `|x m₀ - (a m₀ + σ (f x - f a))| ≤ 2e + δ`. Indeed, by the
chart, `|x m₀ - a m₀| ≤ ‖x - a‖ ≤ f x - f a + e` and `|b m₀ - x m₀| ≤ ‖b - x‖ ≤ f b - f x + e`,
whereas `σ (b m₀ - a m₀) > ‖a - b‖ - δ ≥ f b - f a - e - δ`, so
`σ (x m₀ - a m₀) = σ (b m₀ - a m₀) - σ (b m₀ - x m₀) > f x - f a - 2e - δ`. -/
theorem long_coord_near (hf : ChartOn f N e) {a b x : ℓ^∞(ℕ, ℝ)} (ha : a ∈ N) (hb : b ∈ N)
    (hx : x ∈ N) (hmin : f a ≤ f x) (hmax : f x ≤ f b) {m₀ : ℕ} {σ δ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) (hlong : dist a b - δ < σ * (b m₀ - a m₀)) :
    |x m₀ - (a m₀ + σ * (f x - f a))| ≤ 2 * e + δ := by
  have he : 0 ≤ e := by simpa using hf hx hx
  have hab := (hf.bounds ha hb).1
  have hxa := (hf.bounds hx ha).2
  have hbx := (hf.bounds hb hx).2
  have h₁ := abs_coord_sub_le x a m₀
  have h₂ := abs_coord_sub_le b x m₀
  have h₃ := abs_le.mp (abs_coord_sub_le a b m₀)
  rw [abs_of_nonpos (by linarith : f a - f b ≤ 0)] at hab
  rw [abs_of_nonneg (by linarith : 0 ≤ f x - f a)] at hxa
  rw [abs_of_nonneg (by linarith : 0 ≤ f b - f x)] at hbx
  have h₁' := abs_le.mp (h₁.trans hxa)
  have h₂' := abs_le.mp (h₂.trans hbx)
  rw [abs_le]
  rcases hσ with rfl | rfl <;> constructor <;> linarith

end Envelope

/-- **Charts give geodesics in `ℓ∞`.** Let `N ⊆ ℓ∞` be finite and nonempty, and let `f` be an
`e`-chart of `N`. Then for every `δ > 0` there is a geodesic `L` with `dist(x, L) ≤ 2e + δ` for
all `x ∈ N`. Let `a, b ∈ N` minimize and maximize `f`, choose a coordinate `m₀` in which `a` and
`b` differ by more than `‖a - b‖ - δ`, and the direction `σ = ±1` of `b - a` in it. The geodesic
is the curve of the chart (`chartCurve`) on `[f a, f b]`; it passes within `2e + δ` of every
`x ∈ N` at the parameter `f x`, by `long_coord_near` in coordinate `m₀` and by
`envelope_mem_Icc` (within `e / 2`) in the other coordinates. -/
theorem exists_geodesic_near_chart {N : Finset ℓ^∞(ℕ, ℝ)} (hN : N.Nonempty)
    {f : ℓ^∞(ℕ, ℝ) → ℝ} {e : ℝ} (hf : ChartOn f N e) {δ : ℝ} (hδ : 0 < δ) :
    ∃ L, IsGeodesic L ∧ ∀ x ∈ N, Metric.infDist x L ≤ 2 * e + δ := by
  obtain ⟨z, hz⟩ := id hN
  have he : 0 ≤ e := by simpa using hf hz hz
  obtain ⟨a, ha, hmin⟩ := Finset.exists_min_image N f ⟨z, hz⟩
  obtain ⟨b, hb, hmax⟩ := Finset.exists_max_image N f ⟨z, hz⟩
  obtain ⟨m₀, hm₀⟩ := exists_coord_sub_gt a b hδ
  let σ : ℝ := if a m₀ ≤ b m₀ then 1 else -1
  have hσ : σ = 1 ∨ σ = -1 := by
    dsimp only [σ]
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hσ₁ : |σ| = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  have hlong : dist a b - δ < σ * (b m₀ - a m₀) := by
    dsimp only [σ]
    split_ifs with h
    · rw [abs_of_nonpos (by linarith)] at hm₀
      linarith
    · rw [abs_of_pos (by linarith)] at hm₀
      linarith
  let c := chartCurve hN f e m₀ σ a
  let g : Icc (f a) (f b) → ℓ^∞(ℕ, ℝ) := fun t => c t
  have hg : Isometry g := Isometry.of_dist_eq fun s t => by
    rw [Subtype.dist_eq, Real.dist_eq]
    exact dist_chartCurve hN hσ₁ m₀ a s t
  refine ⟨range g, ⟨f a, f b, hmin b hb, g, hg, rfl⟩, fun x hx => ?_⟩
  have hxI : f x ∈ Icc (f a) (f b) := ⟨hmin x hx, hmax x hx⟩
  refine (Metric.infDist_le_dist_of_mem (mem_range_self ⟨f x, hxI⟩)).trans
    (dist_le_of_coord_le (by linarith) fun m => ?_)
  change |x m - chartCurve hN f e m₀ σ a (f x) m| ≤ 2 * e + δ
  rw [chartCurve_apply]
  split_ifs with hm
  · subst hm
    exact long_coord_near hf ha hb hx (hmin x hx) (hmax x hx) hσ hlong
  · have h := envelope_mem_Icc hN hf m hx
    rw [abs_le]
    constructor <;> linarith

/-- **Charts bound `β^net`.** If the finite set `X (n + 1) ∩ B` of net points in the ball
`B = B(x, A 2^(-n))` has an `e`-chart, `e ≥ 0`, then `β^net(B) · A 2^(-n) ≤ 2e`. -/
theorem netBeta_mul_le_of_chart {X : ℤ → Set ℓ^∞(ℕ, ℝ)} {A : ℝ} {n : ℤ} {x : ℓ^∞(ℕ, ℝ)}
    {f : ℓ^∞(ℕ, ℝ) → ℝ} {e : ℝ} (hs : 0 < A * (2 : ℝ) ^ (-n))
    (hfin : (X (n + 1) ∩ Metric.closedBall x (A * (2 : ℝ) ^ (-n))).Finite)
    (hf : ChartOn f (X (n + 1) ∩ Metric.closedBall x (A * (2 : ℝ) ^ (-n))) e) (he : 0 ≤ e) :
    netBeta X A n x * (A * (2 : ℝ) ^ (-n)) ≤ 2 * e := by
  refine netBeta_mul_le hs (by linarith) fun δ hδ => ?_
  rcases (hfin.toFinset).eq_empty_or_nonempty with h | h
  · refine ⟨{x}, isGeodesic_singleton x, fun y hy => ?_⟩
    exact absurd ((Set.Finite.mem_toFinset hfin).mpr hy) (by rw [h]; exact Finset.notMem_empty y)
  · have hf' : ChartOn f (↑hfin.toFinset : Set ℓ^∞(ℕ, ℝ)) e := by
      rwa [Set.Finite.coe_toFinset]
    obtain ⟨L, hL, hd⟩ := exists_geodesic_near_chart h hf' hδ
    exact ⟨L, hL, fun y hy => hd y ((Set.Finite.mem_toFinset hfin).mpr hy)⟩

end DeterministicInsertion.Extension
