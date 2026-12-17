module

public import DeterministicInsertion.SideTree

/-!
# Parents are monotone in charts, by separation alone

Corollary `cor:parent-monotone` (`LevelTree.up_chart_mono`) states that taking parents is
monotone in an `e`-chart with `3e < r_j`. Its proof uses the priority rule of Step 1 (the parent
is the oldest candidate) through Lemma `lem:parent-mono` (`ChartOn.parent_mono`), whose
hypothesis "`d(u, y) > R` or `d(v, x) > R`" is supplied by the priority rule.

The remark after Corollary `cor:parent-monotone` observes that separation alone suffices if
`6e < r_j`. Indeed, then `2 r_j - 3e > r_{j+1}`, and the first case of the proof of Lemma
`lem:parent-mono`, with `R = r_{j+1}` and `r = r_j`, goes through under the weaker assumption
`d(u, y) > r_j`, which holds by separation. This file formalizes the remark:

* `ChartOn.parent_mono_of_separated`: the variant of Lemma `lem:parent-mono`;
* `SideTree.up_chart_mono_of_separated`: the variant of Corollary `cor:parent-monotone`, for
  trees in which the parent of a node may be any candidate of Step 1 (a `SideTree` has no
  priority rule);
* `LevelTree.up_chart_mono_of_separated`: the same statement for the tree of the algorithm.
-/

@[expose] public section

namespace DeterministicInsertion

section Chart

variable {α : Type*} [PseudoMetricSpace α] {f : α → ℝ} {s : Set α} {e : ℝ}

/-- **Monotone parents without priority** (the variant of Lemma `lem:parent-mono` in the remark
after Corollary `cor:parent-monotone`). Let `u, v, x, y ∈ Y` and `r, R` with `3e < r` and
`R + 3e < 2r`. Suppose that `f(u) < f(v)`, `d(u, v) > R`, `d(x, y) > r`, `d(u, x) ≤ R`,
`d(v, y) ≤ R`, and `d(u, y) > r`. Then `f(x) < f(y)`.

This is the first case of the proof of Lemma `lem:parent-mono`, with the assumption
`d(u, y) > R` weakened to `d(u, y) > r`:
* `f(u) < f(y)`: otherwise `f(y) ≤ f(u) < f(v)`, and
  `d(v, y) ≥ f(v) - f(y) - e ≥ (d(u, v) - e) + (d(u, y) - e) - e > R + r - 3e > R`;
* `f(x) < f(y)`: otherwise `f(u) < f(y) ≤ f(x)`, and
  `d(u, x) ≥ f(x) - f(u) - e ≥ (d(x, y) - e) + (d(u, y) - e) - e > 2r - 3e > R`. -/
theorem ChartOn.parent_mono_of_separated (h : ChartOn f s e)
    {u v x y : α} (hu : u ∈ s) (hv : v ∈ s) (hx : x ∈ s) (hy : y ∈ s)
    {R r : ℝ} (her : 3 * e < r) (hgap : R + 3 * e < 2 * r) (huv : f u < f v)
    (hsep : R < dist u v) (hchildren : r < dist x y)
    (hux : dist u x ≤ R) (hvy : dist v y ≤ R) (huy : r < dist u y) : f x < f y := by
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

end Chart

/-- If `6e < r_j`, then `r_{j+1} + 3e < 2 r_j`, since `r_{j+1} = 3/2 r_j`. -/
theorem scale_succ_add_lt {e : ℝ} {j : ℤ} (he : 6 * e < scale j) :
    scale (j + 1) + 3 * e < 2 * scale j := by
  rw [scale_succ]
  linarith

namespace SideTree

variable {V β : Type*} [PseudoMetricSpace β] (T : SideTree V β)

/-- **Parents are monotone in charts, by separation alone** (the remark after Corollary
`cor:parent-monotone`). Let `g` be an `e`-chart of a set `Y` with `6e < r_j`, and let
`p, q ∈ N_j` with `p, q, up_j(p), up_j(q) ∈ Y` and `g(p) ≤ g(q)`. Then
`g(up_j(p)) ≤ g(up_j(q))`. Here the parents may be any candidates of Step 1.

Suppose that `g(u) < g(v)` for `u = up_j(q)` and `v = up_j(p)`. Then `u ≠ v`, so
`d(u, v) > r_{j+1}` by separation of `N_{j+1}`; also `p ≠ q`, so `d(p, q) > r_j`; and
`d(u, q), d(v, p) ≤ r_{j+1}` (Lemma `lem:ancestors`(a)). Moreover `u ≠ p`: otherwise `p ∈ N_{j+1}`,
so `v = up_j(p) = p = u`. Since `u, p ∈ N_j`, separation gives `d(u, p) > r_j`.
`ChartOn.parent_mono_of_separated`, applied to `u, v, q, p` with `R = r_{j+1}` and `r = r_j`
(`scale_succ_add_lt`), gives `g(q) < g(p)`, a contradiction. -/
theorem up_chart_mono_of_separated {j : ℤ} {p q : V} {f : β → ℝ} {S : Set β} {e : ℝ}
    (hf : ChartOn f S e) (he : 6 * e < scale j) (hp : T.At j p) (hq : T.At j q)
    (hpm : T.point p ∈ S) (hqm : T.point q ∈ S)
    (hppm : T.point (T.up j p) ∈ S) (hqqm : T.point (T.up j q) ∈ S)
    (h : f (T.point p) ≤ f (T.point q)) : f (T.point (T.up j p)) ≤ f (T.point (T.up j q)) := by
  by_contra! hlt
  have hup : T.up j q ≠ T.up j p := fun he => lt_irrefl _ (he ▸ hlt)
  have hsep := T.separated (j + 1) _ _ hup (T.up_at hq) (T.up_at hp)
  have hpq : q ≠ p := fun he => hup (congrArg (T.up j) he)
  have hqsep := T.separated j _ _ hpq hq hp
  have hup' : T.up j q ≠ p := by
    intro he
    have hp₁ : T.At (j + 1) p := he ▸ T.up_at hq
    exact hup (he.trans (T.up_self hp₁).symm)
  have huy := T.separated j _ _ hup' ((T.up_at hq).of_le (by omega)) hp
  have he₀ : 0 ≤ e := (abs_nonneg _).trans (hf hpm hpm)
  exact (not_lt_of_ge h) (hf.parent_mono_of_separated hqqm hppm hqm hpm (by linarith)
    (scale_succ_add_lt he) hlt hsep hqsep (T.up_dist hq) (T.up_dist hp) huy)

end SideTree

/-- **Parents are monotone in charts, by separation alone**, for the tree of the algorithm:
`LevelTree.up_chart_mono` with `6e < r_j` instead of `3e < r_j`, proved without the priority
rule (through `LevelTree.toSideTree`, which forgets it). -/
theorem LevelTree.up_chart_mono_of_separated {V β : Type*} [PseudoMetricSpace β]
    (T : LevelTree V β) {j : ℤ} {p q : V} {f : β → ℝ} {S : Set β} {e : ℝ}
    (hf : ChartOn f S e) (he : 6 * e < scale j) (hp : T.At j p) (hq : T.At j q)
    (hpm : T.point p ∈ S) (hqm : T.point q ∈ S)
    (hppm : T.point (T.up j p) ∈ S) (hqqm : T.point (T.up j q) ∈ S)
    (h : f (T.point p) ≤ f (T.point q)) : f (T.point (T.up j p)) ≤ f (T.point (T.up j q)) := by
  have h' := T.toSideTree.up_chart_mono_of_separated hf he hp hq hpm hqm
    (by rwa [T.toSideTree_up]) (by rwa [T.toSideTree_up]) h
  rwa [T.toSideTree_up, T.toSideTree_up] at h'

end DeterministicInsertion
