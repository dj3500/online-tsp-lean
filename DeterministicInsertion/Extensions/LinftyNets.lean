module

public import DeterministicInsertion.Extensions.DavidSchul
public import DeterministicInsertion.Extensions.LinftyCharts

/-! # Nets in `ℓ∞` without doubling

Corollary `cor:ellinfty` of the paper, a version of Corollary C of David and Schul without the
doubling condition. For a connected set `Γ ⊆ ℓ∞` and sets `X n ⊆ Γ` of points at mutual distances
at least `2^(-n)`, the `β`-numbers `β^net` of the balls `B(x, A 2^(-n))`, `x ∈ X n`, which measure
how close the net points `X (n + 1) ∩ B` are to a geodesic of `ℓ∞`, satisfy
`∑ β^net(B)^p diam(Γ ∩ B) ≤ C(A, p) H¹(Γ)` for every `p > 1`.

The proof follows the proof of the David–Schul estimate (`DavidSchul.lean`), with a different
reason for chart failures, and does not use the ordering lemma of Hahlomaa on which the proof of
David and Schul relies. If the center of a ball is not a chart failure at the level `j` of the ball
and precision `m`, then the net points in the ball have an `η_m r_j`-chart, `η_m = 2^(-m) ε`, so
they lie close to a geodesic (`exists_geodesic_near_chart`), and `β^net ≤ 3 η_m`. Hence a ball
with `β^net > 3 η_m` has a chart failure at its center, and these failures are counted with the
chart-failure estimate at every precision (`thm:precision`). The `β`-numbers `β∞` of `thm:ds`
only satisfy `β∞² ≤ 4.5 η_m` at such balls; this is why every `p > 1` suffices here, whereas
`thm:ds` needs `p > 2`. -/

@[expose] public section

open Set MeasureTheory
open scoped BigOperators Classical lp ENNReal

namespace DeterministicInsertion.Extension

/-! ### Separated sets in connected spaces of finite length are finite -/

section Hausdorff

variable {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- In a connected space, the closed ball `B(v, r)` has `H¹ ≥ r` if some point is at distance at
least `r` from `v`: the distance to `v` is `1`-Lipschitz and maps the ball onto a set containing
`[0, r]`. (The same argument as in the proof of `finite_sample_tour`.) -/
theorem closedBall_hausdorff_ge (hY : IsPreconnected (univ : Set Y)) {v w : Y} {r : ℝ}
    (hw : r ≤ dist w v) : ENNReal.ofReal r ≤ μH[1] (Metric.closedBall v r) := by
  let f := fun y : Y => dist y v
  have hl : LipschitzWith 1 f := LipschitzWith.dist_left v
  have hI : Icc 0 r ⊆ f '' Metric.closedBall v r := by
    intro x hx
    have hin : x ∈ Icc (f v) (f w) := ⟨by simpa [f] using hx.1, hx.2.trans hw⟩
    obtain ⟨u, _, hu⟩ := hY.intermediate_value (mem_univ v) (mem_univ w)
      hl.continuous.continuousOn hin
    exact ⟨u, show f u ≤ r by rw [hu]; exact hx.2, hu⟩
  calc
    ENNReal.ofReal r = μH[1] (Icc 0 r) := by rw [hausdorffMeasure_real, Real.volume_Icc, sub_zero]
    _ ≤ μH[1] (f '' Metric.closedBall v r) := measure_mono hI
    _ ≤ _ := by
      simpa using
        hl.hausdorffMeasure_image_le (by norm_num : (0 : ℝ) ≤ 1) (Metric.closedBall v r)

/-- A finite set `V` of at least two points with mutual distances more than `u` in a connected
space satisfies `|V| u / 2 ≤ H¹`: the balls of radius `u / 2` around its points are disjoint and
each has `H¹ ≥ u / 2`. (The same argument as in the proof of `finite_sample_tour`.) -/
theorem separated_card_mul_le (hY : IsPreconnected (univ : Set Y))
    (hH : μH[1] (univ : Set Y) ≠ ⊤) {u : ℝ} (hu : 0 < u) (V : Finset Y)
    (hcard : 1 < V.card) (hV : (↑V : Set Y).Pairwise fun x y => u < dist x y) :
    (V.card : ℝ) * (u / 2) ≤ (μH[1] (univ : Set Y)).toReal := by
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hcard
  let B := fun v : Y => Metric.closedBall v (u / 2)
  have hlow (v : Y) (hv : v ∈ V) : ENNReal.ofReal (u / 2) ≤ μH[1] (B v) := by
    by_cases h : a = v
    · subst v
      exact closedBall_hausdorff_ge hY (w := b) (by linarith [hV hb ha hab.symm])
    · exact closedBall_hausdorff_ge hY (w := a) (by linarith [hV ha hv h])
  have hdis : (↑V : Set Y).PairwiseDisjoint B := by
    intro v hv w hw h
    refine Set.disjoint_left.mpr fun x hx hy => ?_
    have ht := dist_triangle v x w
    rw [dist_comm v x] at ht
    have hx' : dist x v ≤ u / 2 := hx
    have hy' : dist x w ≤ u / 2 := hy
    linarith [hV hv hw h]
  have hsum : ∑ v ∈ V, ENNReal.ofReal (u / 2) ≤ μH[1] (univ : Set Y) :=
    (Finset.sum_le_sum hlow).trans (by
      rw [← measure_biUnion_finset hdis (fun _ _ => Metric.isClosed_closedBall.measurableSet)]
      exact measure_mono (subset_univ _))
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity), Finset.sum_const,
    nsmul_eq_mul] at hsum
  exact (ENNReal.ofReal_le_iff_le_toReal hH).mp hsum

/-- **Separated sets are finite.** In a connected space `Y` with `H¹(Y) < ∞`, every set of points
with mutual distances at least `u > 0` is finite: by `separated_card_mul_le`, its finite subsets
have at most `4 H¹(Y) / u + 1` points. -/
theorem separated_finite (hY : IsPreconnected (univ : Set Y)) (hH : μH[1] (univ : Set Y) ≠ ⊤)
    {u : ℝ} (hu : 0 < u) {V : Set Y} (hV : V.Pairwise fun x y => u ≤ dist x y) : V.Finite := by
  by_contra hinf
  let H := (μH[1] (univ : Set Y)).toReal
  obtain ⟨W, hWV, hW⟩ := Set.Infinite.exists_subset_card_eq hinf (⌈4 * H / u⌉₊ + 2)
  have h := separated_card_mul_le hY hH (half_pos hu) W (by omega)
    (fun x hx y hy hxy => by linarith [hV (hWV hx) (hWV hy) hxy])
  rw [hW] at h
  push_cast at h
  have hc := (div_le_iff₀ hu).mp (Nat.le_ceil (4 * H / u))
  nlinarith

end Hausdorff

/-! ### Counting chart failures at the levels of dyadic balls -/

/-- Levels of the balls of radius `s_i = A 2^(-i)`: if `s_i ≤ r_{lev i} < (3/2) s_i` for all `i`,
then different scales have different levels, because `s_i ≥ 2 s_{i'}` for `i < i'`, whereas two
radii below the same `r_j` and above `(2/3) r_j` differ by a factor less than `3/2`. -/
theorem level_injective {A : ℝ} (hA : 0 < A) {lev : ℤ → ℤ}
    (hlev : ∀ i, ballRadius A i ≤ scale (lev i) ∧ scale (lev i) < 3 / 2 * ballRadius A i) :
    Function.Injective lev := by
  have h (i j : ℤ) (hij : i < j) : lev i ≠ lev j := by
    intro he
    have h₀ := hlev i
    have h₁ := hlev j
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

/-- The level `r_{j-1} < s_i ≤ r_j` of a ball radius, so that `s_i ≤ r_j < (3/2) s_i`. -/
theorem roundUp_ballRadius_bounds {A : ℝ} (hA : 0 < A) (i : ℤ) :
    ballRadius A i ≤ scale (roundUp (ballRadius A i) (ballRadius_pos hA i)) ∧
      scale (roundUp (ballRadius A i) (ballRadius_pos hA i)) < 3 / 2 * ballRadius A i := by
  obtain ⟨h₁, h₂⟩ := roundUp_spec (ballRadius A i) (ballRadius_pos hA i)
  rw [scale_pred] at h₁
  exact ⟨h₂, by linarith⟩

/-- **Counting chart failures at dyadic balls.** This is the counting part of the proof of
`lem:beta-level`, for an arbitrary reason of the chart failures. Let `S` be a finite sample of a
metric space with a tour `P`, let `A > 0`, and let `a ≥ 0` with `A ≤ r_a`. Let `E` be a finite
family of balls; the ball `q` has scale `sc q`, radius `s_{sc q} = A 2^(-sc q)`, and center
`ctr q ∈ S`, and distinct balls of the same scale `i` have centers at distance at least `2^(-i)`.
If the center of every ball `q` is a chart failure, at precision `m`, of the tour curve of `P` at
the level `lev (sc q)` of the ball, with `s_i ≤ r_{lev i} < (3/2) s_i`, then
`∑_{q ∈ E} s_{sc q} ≤ Π_a (m + 1) 2^m L`, where `L` is the length of the tour.

Proof: the centers at level `j` come from a single scale `i` (`level_injective`), so they are
`2^(-i)`-separated, and `2^(-i) = s_i / A > (2/3) r_j / r_a = (2/3) r_{j-a}`. So
`chart_failure_weight_variable` (`thm:precision`) bounds `∑_j r_j |T_j|`, where `T_j` is the set
of centers at level `j`. The map `q ↦ (lev (sc q), ctr q)` is injective, and
`s_{sc q} ≤ r_{lev (sc q)}`. -/
theorem dyadic_failure_weight {Y : Type*} [PseudoMetricSpace Y] {S : Finset Y}
    (P : OfflineTour S) {A : ℝ} (hA : 0 < A) (a m : ℕ) (ha : A ≤ scale a) {lev : ℤ → ℤ}
    (hlev : ∀ i, ballRadius A i ≤ scale (lev i) ∧ scale (lev i) < 3 / 2 * ballRadius A i)
    {ι : Type*} (E : Finset ι) (sc : ι → ℤ) (ctr : ι → Y) (hS : ∀ q ∈ E, ctr q ∈ S)
    (hsep : ∀ q ∈ E, ∀ q' ∈ E, q ≠ q' → sc q = sc q' →
      (2 : ℝ) ^ (-sc q) ≤ dist (ctr q) (ctr q'))
    (hfail : ∀ q ∈ E, ChartFailure P.frame m (lev (sc q)) (distanceVertex S (ctr q))) :
    ∑ q ∈ E, ballRadius A (sc q) ≤ chartConstant a * ((m : ℝ) + 1) * 2 ^ m * P.length := by
  classical
  have hinj := level_injective hA hlev
  let c : ι → (S → ℝ) := fun q => distanceVertex S (ctr q)
  let k : ι → ℤ := fun q => lev (sc q)
  let J := E.image k
  let T : ℤ → Finset (S → ℝ) := fun j => (E.filter fun q => k q = j).image c
  have hc {q : ι} (hq : q ∈ E) (q' : ι) : dist (c q) (c q') = dist (ctr q) (ctr q') :=
    distanceVertex_eq S (hS q hq)
  have hTs : ∀ j ∈ J, ∀ z ∈ T j, z ∈ P.frame.sites := by
    intro j _ z hz
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hz
    exact P.mem_sites.mpr ⟨ctr q, hS q (Finset.mem_filter.mp hq).1, rfl⟩
  have hTsep : ∀ j ∈ J, (↑(T j) : Set (S → ℝ)).Pairwise
      fun u v => (2 / 3) * scale (j - a) < dist u v := by
    intro j _ u hu v hv hne
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨q', hq', rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨hqE, hqj⟩ := Finset.mem_filter.mp hq
    obtain ⟨hq'E, hq'j⟩ := Finset.mem_filter.mp hq'
    have hi : sc q = sc q' := hinj (hqj.trans hq'j.symm)
    have hd := hsep q hqE q' hq'E (fun h => hne (by rw [h])) hi
    rw [hc hqE q']
    have h₀ : scale j < 3 / 2 * ballRadius A (sc q) := hqj ▸ (hlev (sc q)).2
    have hh : scale (j - a) * scale a = scale j := by rw [← scale_add, sub_add_cancel]
    have hmul := mul_le_mul_of_nonneg_left ha (scale_pos (j - a)).le
    have ht : (2 / 3) * scale (j - a) < (2 : ℝ) ^ (-sc q) := by
      apply (mul_lt_mul_iff_right₀ hA).mp
      unfold ballRadius at h₀
      nlinarith only [h₀, hh, hmul]
    exact ht.trans_le hd
  have hTfail : ∀ j ∈ J, ∀ z ∈ T j, ChartFailure P.frame m j z := by
    intro j _ z hz
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hqE, hqj⟩ := Finset.mem_filter.mp hq
    rw [← hqj]
    exact hfail q hqE
  have hw := chart_failure_weight_variable P.frame m a J T hTs hTsep hTfail
  let dest : ι → Σ _ : ℤ, (S → ℝ) := fun q => ⟨k q, c q⟩
  have hd : InjOn dest E := by
    intro q hq q' hq' he
    have hi : sc q = sc q' := hinj (congrArg Sigma.fst he)
    have hj : c q = c q' := congrArg (fun z : Σ _ : ℤ, (S → ℝ) => z.2) he
    by_contra hne
    have h₀ := hc hq q'
    rw [hj, dist_self] at h₀
    have h₁ := hsep q hq q' hq' hne hi
    linarith [zpow_pos (by norm_num : (0 : ℝ) < 2) (-sc q)]
  have hsum : ∑ q ∈ E, ballRadius A (sc q) ≤ ∑ j ∈ J, scale j * (T j).card :=
    calc
      _ ≤ ∑ z ∈ J.sigma T, scale z.1 := by
        refine Finset.sum_le_sum_of_injOn dest hd ?_ (fun q _ => (hlev (sc q)).1)
          (fun z _ _ => (scale_pos z.1).le)
        intro z hz
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hz
        exact Finset.mem_sigma.mpr ⟨Finset.mem_image_of_mem _ hq,
          Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hq, rfl⟩)⟩
      _ = _ := by simp [Finset.sum_sigma, mul_comm, nsmul_eq_mul]
  exact hsum.trans hw

/-! ### Balls with large `β^net` -/

/-- **Large `β^net` forces a chart failure.** Let `Γ ⊆ ℓ∞`, and let `P` be a tour of a finite
sample `S` of `Γ`. Let `x ∈ S`, let `s = A 2^(-n) > 0`, and let `j` be a level with
`s ≤ r_j < (3/2) s`. Suppose that the set `X (n + 1) ∩ B(x, s)` is finite and contained in the
sample. If `β^net(B(x, s)) > 3 η_m`, then `x` is a chart failure of the tour curve of `P` at level
`j` and precision `m`.

Proof: otherwise the domain `Dom_j(x)` has an `η_m r_j`-chart. The points of `X (n + 1) ∩ B(x, s)`
are sample points within distance `s ≤ r_j` of `x`, so they lie in the domain, and the chart is an
`η_m r_j`-chart of them (the tour curve is isometric on the sample). By
`netBeta_mul_le_of_chart`, `β^net(B(x, s)) s ≤ 2 η_m r_j < 3 η_m s`. -/
theorem chartFailure_of_netBeta {Γ : Set ℓ^∞(ℕ, ℝ)} {S : Finset Γ} (P : OfflineTour S)
    {X : ℤ → Set ℓ^∞(ℕ, ℝ)} {A : ℝ} {n j : ℤ} {x : Γ} (m : ℕ)
    (hs : 0 < A * (2 : ℝ) ^ (-n))
    (hj : A * (2 : ℝ) ^ (-n) ≤ scale j ∧ scale j < 3 / 2 * (A * (2 : ℝ) ^ (-n)))
    (hx : x ∈ S)
    (hfin : (X (n + 1) ∩ Metric.closedBall (x : ℓ^∞(ℕ, ℝ)) (A * (2 : ℝ) ^ (-n))).Finite)
    (hNS : ∀ y ∈ X (n + 1) ∩ Metric.closedBall (x : ℓ^∞(ℕ, ℝ)) (A * (2 : ℝ) ^ (-n)),
      ∃ h : y ∈ Γ, (⟨y, h⟩ : Γ) ∈ S)
    (hβ : 3 * precision m < netBeta X A n x) :
    ChartFailure P.frame m j (distanceVertex S x) := by
  rintro ⟨φ, hφ⟩
  let f : ℓ^∞(ℕ, ℝ) → ℝ := fun y => if h : y ∈ Γ then φ (distanceVertex S ⟨y, h⟩) else 0
  have hdom (y : Γ) (hy : y ∈ S) (hd : dist (y : ℓ^∞(ℕ, ℝ)) x ≤ A * (2 : ℝ) ^ (-n)) :
      distanceVertex S y ∈ P.frame.domain (distanceVertex S x) j := by
    refine P.frame.in_domain (P.frame.visited (P.mem_sites.mpr ⟨y, hy, rfl⟩)) ?_
    rw [distanceVertex_eq S hx, dist_comm]
    change dist (y : ℓ^∞(ℕ, ℝ)) x ≤ 256 * scale j
    linarith [scale_pos j]
  have hchart : ChartOn f (X (n + 1) ∩ Metric.closedBall (x : ℓ^∞(ℕ, ℝ)) (A * (2 : ℝ) ^ (-n)))
      (precision m * scale j) := by
    intro y hy y' hy'
    obtain ⟨h, hyS⟩ := hNS y hy
    obtain ⟨h', hyS'⟩ := hNS y' hy'
    have hc := hφ (hdom ⟨y, h⟩ hyS (Metric.mem_closedBall.mp hy.2))
      (hdom ⟨y', h'⟩ hyS' (Metric.mem_closedBall.mp hy'.2))
    rw [distanceVertex_eq S hyS, Subtype.dist_eq] at hc
    simpa only [f, dite_eq_left h, dite_eq_left h'] using hc
  have hη := precision_pos m
  have hb := netBeta_mul_le_of_chart hs hfin hchart (by positivity [scale_pos j])
  have h₁ := mul_lt_mul_of_pos_right hβ hs
  have h₂ := mul_lt_mul_of_pos_left hj.2 hη
  linarith

/-- **Balls with large `β^net`** (the analogue of `lem:beta-level`). Let `Γ ⊆ ℓ∞` be connected
with `H¹(Γ) < ∞`, let `A ≥ 1`, and let `X n ⊆ Γ` be sets of points with mutual distances at least
`2^(-n)`. Let `a, m ≥ 0` with `A ≤ r_a`, and let `E` be a finite set of pairs `(n, x)`, `x ∈ X n`,
with `β^net(B(x, A 2^(-n))) > 3 η_m`. Then `∑_{(n, x) ∈ E} A 2^(-n) ≤ 8 Π_a (m + 1) 2^m H¹(Γ)`.

Proof: every `X n` is finite (`separated_finite`). Let `S` be the finite sample of `Γ` that
consists of all centers `x` and all points of `X (n + 1) ∩ B(x, A 2^(-n))` for `(n, x) ∈ E`. It has
a tour of length at most `8 H¹(Γ)` (`finite_sample_tour`, `lem:sample-tour`). By
`chartFailure_of_netBeta`, every center is a chart failure of its tour curve at the level of its
ball and precision `m`, and `dyadic_failure_weight` counts them. -/
theorem net_beta_level_weight [MeasurableSpace ℓ^∞(ℕ, ℝ)] [BorelSpace ℓ^∞(ℕ, ℝ)]
    {Γ : Set ℓ^∞(ℕ, ℝ)} (hΓ : IsPreconnected Γ) (hH : μH[1] Γ ≠ ⊤)
    {A : ℝ} (hA : 1 ≤ A) {X : ℤ → Set ℓ^∞(ℕ, ℝ)} (hXΓ : ∀ n, X n ⊆ Γ)
    (hsep : ∀ n, (X n).Pairwise fun x y => (2 : ℝ) ^ (-n) ≤ dist x y)
    (a m : ℕ) (ha : A ≤ scale a) (E : Finset {q : ℤ × ℓ^∞(ℕ, ℝ) // q.2 ∈ X q.1})
    (hlarge : ∀ q ∈ E, 3 * precision m < netBeta X A q.1.1 q.1.2) :
    ∑ q ∈ E, ballRadius A q.1.1 ≤
      8 * chartConstant a * ((m : ℝ) + 1) * 2 ^ m * (μH[1] Γ).toReal := by
  classical
  have hA₀ : 0 < A := zero_lt_one.trans_le hA
  have hY : IsPreconnected (univ : Set Γ) :=
    (isPreconnected_iff_preconnectedSpace.mp hΓ).isPreconnected_univ
  have hHΓ : μH[1] (univ : Set Γ) = μH[1] Γ := by
    rw [← isometry_subtype_coe.hausdorffMeasure_image (Or.inl zero_le_one) univ,
      Subtype.coe_image_univ]
  have hHY : μH[1] (univ : Set Γ) ≠ ⊤ := hHΓ ▸ hH
  have hfinX (n : ℤ) : (X n).Finite := by
    have h := separated_finite hY hHY (u := (2 : ℝ) ^ (-n)) (by positivity)
      (V := Subtype.val ⁻¹' X n)
      (fun y hy y' hy' hne => hsep n hy hy' (Subtype.coe_injective.ne hne))
    have h' := h.image Subtype.val
    rwa [Subtype.image_preimage_coe, inter_eq_right.mpr (hXΓ n)] at h'
  let N := fun q : {q : ℤ × ℓ^∞(ℕ, ℝ) // q.2 ∈ X q.1} =>
    X (q.1.1 + 1) ∩ Metric.closedBall q.1.2 (A * (2 : ℝ) ^ (-q.1.1))
  have hfinN (q : {q : ℤ × ℓ^∞(ℕ, ℝ) // q.2 ∈ X q.1}) : (N q).Finite :=
    (hfinX _).subset inter_subset_left
  let C : Finset ℓ^∞(ℕ, ℝ) := E.image (fun q => q.1.2) ∪ E.biUnion fun q => (hfinN q).toFinset
  let S : Finset Γ := C.subtype (· ∈ Γ)
  let ctr := fun q : {q : ℤ × ℓ^∞(ℕ, ℝ) // q.2 ∈ X q.1} => (⟨q.1.2, hXΓ _ q.2⟩ : Γ)
  have hctr (q) (hq : q ∈ E) : ctr q ∈ S :=
    Finset.mem_subtype.mpr (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hq))
  have hNS (q) (hq : q ∈ E) : ∀ y ∈ N q, ∃ h : y ∈ Γ, (⟨y, h⟩ : Γ) ∈ S := fun y hy =>
    ⟨hXΓ _ hy.1, Finset.mem_subtype.mpr (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨q, hq, (hfinN q).mem_toFinset.mpr hy⟩))⟩
  rcases E.eq_empty_or_nonempty with hE | hE
  · rw [hE, Finset.sum_empty]
    positivity [chartConstant_pos a]
  obtain ⟨l, -, hl, hlen⟩ := finite_sample_tour hY hHY S
  cases l with
  | nil =>
    obtain ⟨q, hq⟩ := hE
    have h := hctr q hq
    rw [← hl] at h
    simp at h
  | cons p l =>
    let P : OfflineTour S := ⟨p, l, fun z => by
      rw [← hl]
      exact (@List.mem_toFinset _ (fun a b => Classical.propDecidable (a = b)) (p :: l) z).symm⟩
    let lev := fun i => roundUp (ballRadius A i) (ballRadius_pos hA₀ i)
    have hlev := roundUp_ballRadius_bounds hA₀
    have hw := dyadic_failure_weight P hA₀ a m ha (lev := lev) hlev E (fun q => q.1.1) ctr hctr
      (by
        intro q hq q' hq' hne hi
        have hx : q.1.2 ≠ q'.1.2 := fun h => hne (Subtype.ext (Prod.ext hi h))
        exact hsep q.1.1 q.2 (hi ▸ q'.2) hx)
      (fun q hq => chartFailure_of_netBeta P m (ballRadius_pos hA₀ q.1.1) (hlev q.1.1)
        (hctr q hq) (hfinN q) (hNS q hq) (hlarge q hq))
    have hL : P.length ≤ 8 * (μH[1] (univ : Set Γ)).toReal := hlen
    rw [hHΓ] at hL
    have hm := mul_le_mul_of_nonneg_left hL
      (show 0 ≤ chartConstant a * ((m : ℝ) + 1) * 2 ^ m by positivity [chartConstant_pos a])
    linarith only [hw, hm]

/-! ### Summing over all precisions -/

/-- Every `β ∈ (0, 1]` lies in a dyadic band `(2^(-m-1), 2^(-m)]`. -/
theorem exists_band {b : ℝ} (hb : 0 < b) (h₁ : b ≤ 1) :
    ∃ m : ℕ, 1 / 2 ^ (m + 1) < b ∧ b ≤ 1 / 2 ^ m := by
  classical
  have hex : ∃ m : ℕ, 1 / (2 : ℝ) ^ (m + 1) < b := by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hb (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨n, lt_of_le_of_lt ?_ hn⟩
    rw [one_div_pow]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h | h
  · rw [h, pow_zero, div_one]
    exact h₁
  · have h₂ : 1 ≤ Nat.find hex := h
    have h' := Nat.find_min hex (Nat.sub_lt h one_pos)
    rwa [Nat.sub_add_cancel h₂, not_lt] at h'

/-- The weight of band `m`: `2^(-mp) · 2^m = (2^(1-p))^m`. -/
theorem band_power (p : ℝ) (m : ℕ) :
    (1 / (2 : ℝ) ^ m) ^ p * (2 : ℝ) ^ m = ((2 : ℝ) ^ (1 - p)) ^ m := by
  rw [← Real.rpow_natCast (2 : ℝ) m, Real.div_rpow (by norm_num) (by positivity), Real.one_rpow,
    ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast ((2 : ℝ) ^ (1 - p)) m,
    ← Real.rpow_mul (by norm_num), one_div_mul_eq_div, ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
  congr 1
  ring

/-- `∑_{m ≥ 0} (m + 1) r^m = 1 / (1 - r)^2` for `0 ≤ r < 1`, so every finite part of this series
is at most `1 / (1 - r)^2`. -/
theorem weighted_geometric_le {r : ℝ} (h₀ : 0 ≤ r) (hr : r < 1) (M : Finset ℕ) :
    ∑ m ∈ M, ((m : ℝ) + 1) * r ^ m ≤ (1 - r)⁻¹ ^ (2 : ℕ) := by
  have hn : ‖r‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg h₀]
  have h := (hasSum_coe_mul_geometric_of_norm_lt_one hn).add (hasSum_geometric_of_norm_lt_one hn)
  have he : r / (1 - r) ^ 2 + (1 - r)⁻¹ = (1 - r)⁻¹ ^ (2 : ℕ) := by
    field_simp [ne_of_gt (sub_pos.mpr hr)]
    ring
  rw [he] at h
  have hef : (fun m : ℕ => ((m : ℝ) + 1) * r ^ m) = (fun m : ℕ => (m : ℝ) * r ^ m + r ^ m) := by
    funext m
    ring
  rw [← hef] at h
  exact (h.summable.sum_le_tsum M fun m _ => by positivity).trans_eq h.tsum_eq

/-- The constant of the corollary: `C = 16 Π_a / (1 - 2^(1-p))^2`, where `Π_a` is the constant of
`thm:precision` for an integer `a ≥ 0` with `A ≤ r_a`. -/
noncomputable def netBetaConstant (a : ℕ) (p : ℝ) : ℝ :=
  16 * chartConstant a / (1 - (2 : ℝ) ^ (1 - p)) ^ (2 : ℕ)

private theorem rpow_one_sub_bounds {p : ℝ} (hp : 1 < p) :
    0 < (2 : ℝ) ^ (1 - p) ∧ (2 : ℝ) ^ (1 - p) < 1 := by
  refine ⟨Real.rpow_pos_of_pos (by norm_num) _, ?_⟩
  simpa only [Real.rpow_zero] using Real.rpow_lt_rpow_of_exponent_lt
    (by norm_num : (1 : ℝ) < 2) (show 1 - p < 0 by linarith)

theorem netBetaConstant_pos (a : ℕ) {p : ℝ} (hp : 1 < p) : 0 < netBetaConstant a p := by
  have h := (rpow_one_sub_bounds hp).2
  unfold netBetaConstant
  exact div_pos (by positivity [chartConstant_pos a]) (pow_pos (sub_pos.mpr h) _)

/-- **The finite sums.** For every finite set `E` of pairs `(n, x)`, `x ∈ X n`,
`∑_{(n, x) ∈ E} β^net(B)^p diam(Γ ∩ B) ≤ C H¹(Γ)` with `B = B(x, A 2^(-n))` and
`C = netBetaConstant a p`.

Proof: pairs with `β^net(B) = 0` contribute nothing. Since `β^net(B) ≤ 1`, every other pair lies
in a band `2^(-m-1) < β^net(B) ≤ 2^(-m)`, `m ≥ 0`. Then `β^net(B) > 3 η_m`, because `6 ε < 1`, so
by `net_beta_level_weight` the radii in band `m` add up to at most `8 Π_a (m + 1) 2^m H¹(Γ)`. As
`diam(Γ ∩ B) ≤ 2 A 2^(-n)`, band `m` contributes at most
`2^(-mp) · 2 · 8 Π_a (m + 1) 2^m H¹(Γ) = 16 Π_a (m + 1) (2^(1-p))^m H¹(Γ)`, and
`∑_m (m + 1) q^m = 1 / (1 - q)^2` for `q = 2^(1-p) < 1`. -/
theorem net_beta_finite_sum [MeasurableSpace ℓ^∞(ℕ, ℝ)] [BorelSpace ℓ^∞(ℕ, ℝ)]
    {Γ : Set ℓ^∞(ℕ, ℝ)} (hΓ : IsPreconnected Γ) (hH : μH[1] Γ ≠ ⊤)
    {A p : ℝ} (hA : 1 ≤ A) (hp : 1 < p) {X : ℤ → Set ℓ^∞(ℕ, ℝ)} (hXΓ : ∀ n, X n ⊆ Γ)
    (hsep : ∀ n, (X n).Pairwise fun x y => (2 : ℝ) ^ (-n) ≤ dist x y)
    (a : ℕ) (ha : A ≤ scale a) (E : Finset {q : ℤ × ℓ^∞(ℕ, ℝ) // q.2 ∈ X q.1}) :
    ∑ q ∈ E, netBeta X A q.1.1 q.1.2 ^ p *
        Metric.diam (Γ ∩ Metric.closedBall q.1.2 (A * (2 : ℝ) ^ (-q.1.1))) ≤
      netBetaConstant a p * (μH[1] Γ).toReal := by
  classical
  have hA₀ : 0 < A := zero_lt_one.trans_le hA
  have hp₀ : 0 < p := by linarith
  let H := (μH[1] Γ).toReal
  let ι := {q : ℤ × ℓ^∞(ℕ, ℝ) // q.2 ∈ X q.1}
  let b := fun q : ι => netBeta X A q.1.1 q.1.2
  let s := fun q : ι => ballRadius A q.1.1
  let d := fun q : ι => Metric.diam (Γ ∩ Metric.closedBall q.1.2 (A * (2 : ℝ) ^ (-q.1.1)))
  let c := fun q : ι => b q ^ p * d q
  have hs (q : ι) : 0 < s q := ballRadius_pos hA₀ q.1.1
  have hb (q : ι) : 0 ≤ b q ∧ b q ≤ 1 :=
    ⟨netBeta_nonneg X _ _ (hs q).le, netBeta_le_one X _ _ (hs q)⟩
  have hd (q : ι) : d q ≤ 2 * s q :=
    (Metric.diam_mono inter_subset_right Metric.isBounded_closedBall).trans
      (Metric.diam_closedBall (hs q).le)
  let D := E.filter (fun q => 0 < b q)
  have hD : ∑ q ∈ D, c q = ∑ q ∈ E, c q := by
    refine Finset.sum_subset (Finset.filter_subset _ _) fun q hq hn => ?_
    have hz : b q = 0 :=
      le_antisymm (le_of_not_gt fun h => hn (Finset.mem_filter.mpr ⟨hq, h⟩)) (hb q).1
    simp [c, hz, Real.zero_rpow hp₀.ne']
  let band := fun q : ι => if h : 0 < b q then (exists_band h (hb q).2).choose else 0
  have hband (q : ι) (hq : q ∈ D) : 1 / 2 ^ (band q + 1) < b q ∧ b q ≤ 1 / 2 ^ band q := by
    have h := (Finset.mem_filter.mp hq).2
    simpa only [band, dite_eq_left h] using (exists_band h (hb q).2).choose_spec
  let M := D.image band
  let K := 16 * chartConstant a * H
  let r := (2 : ℝ) ^ (1 - p)
  have hr := rpow_one_sub_bounds hp
  have hsum : ∑ q ∈ D, c q ≤ ∑ m ∈ M, K * (((m : ℝ) + 1) * r ^ m) := by
    rw [← Finset.sum_fiberwise_of_maps_to (fun q hq => Finset.mem_image_of_mem band hq)]
    refine Finset.sum_le_sum fun m _ => ?_
    let D' := D.filter (fun q => band q = m)
    have hmem {q : ι} (hq : q ∈ D') : q ∈ D ∧ band q = m := Finset.mem_filter.mp hq
    have hL := net_beta_level_weight hΓ hH hA hXΓ hsep a m ha D' fun q hq => by
      have h := (hband q (hmem hq).1).1
      rw [(hmem hq).2] at h
      have hε : 3 * precision m ≤ 1 / 2 ^ (m + 1) := by
        have h2 : (0 : ℝ) < 1 / 2 ^ m := by positivity
        have e₁ : 3 * precision m = (3 * ε) * (1 / 2 ^ m) := by unfold precision; ring
        have e₂ : (1 : ℝ) / 2 ^ (m + 1) = (1 / 2) * (1 / 2 ^ m) := by rw [pow_succ]; ring
        rw [e₁, e₂]
        exact mul_le_mul_of_nonneg_right (by norm_num [ε]) h2.le
      exact hε.trans_lt h
    have h₀ : ∑ q ∈ D', c q ≤ 2 * (1 / (2 : ℝ) ^ m) ^ p * ∑ q ∈ D', s q := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun q hq => ?_
      have h := (hband q (hmem hq).1).2
      rw [(hmem hq).2] at h
      have hbp : b q ^ p ≤ (1 / (2 : ℝ) ^ m) ^ p := Real.rpow_le_rpow (hb q).1 h hp₀.le
      have hdq := hd q
      have hb0 : 0 ≤ b q ^ p := Real.rpow_nonneg (hb q).1 p
      have hd0 : 0 ≤ d q := Metric.diam_nonneg
      calc
        c q ≤ (1 / (2 : ℝ) ^ m) ^ p * (2 * s q) :=
          mul_le_mul hbp hdq hd0 (Real.rpow_nonneg (by positivity) p)
        _ = _ := by ring
    have h₁ := mul_le_mul_of_nonneg_left hL
      (show 0 ≤ 2 * (1 / (2 : ℝ) ^ m) ^ p by positivity)
    have he : 2 * (1 / (2 : ℝ) ^ m) ^ p *
        (8 * chartConstant a * ((m : ℝ) + 1) * 2 ^ m * H) = K * (((m : ℝ) + 1) * r ^ m) := by
      calc
        _ = ((1 / (2 : ℝ) ^ m) ^ p * (2 : ℝ) ^ m) * (16 * chartConstant a * ((m : ℝ) + 1) * H) := by
          ring
        _ = _ := by rw [band_power]; dsimp only [K, r]; ring
    exact h₀.trans (h₁.trans_eq he)
  have hupper : ∑ m ∈ M, K * (((m : ℝ) + 1) * r ^ m) ≤ K * ((1 - r)⁻¹ ^ (2 : ℕ)) := by
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (weighted_geometric_le hr.1.le hr.2 M)
      (by positivity [chartConstant_pos a, ENNReal.toReal_nonneg (a := μH[1] Γ)])
  change ∑ q ∈ E, c q ≤ netBetaConstant a p * H
  rw [← hD]
  exact (hsum.trans hupper).trans_eq (by
    unfold netBetaConstant
    rw [inv_pow]
    dsimp only [K, r]
    ring)

/-- The corollary with the explicit constant `netBetaConstant a p`, for an integer `a ≥ 0` with
`A ≤ r_a`. The sum is the supremum of its finite subsums (`net_beta_finite_sum`); if
`H¹(Γ) = ∞` there is nothing to prove. -/
theorem net_beta_explicit [MeasurableSpace ℓ^∞(ℕ, ℝ)] [BorelSpace ℓ^∞(ℕ, ℝ)]
    {Γ : Set ℓ^∞(ℕ, ℝ)} (hΓ : IsPreconnected Γ) {A p : ℝ} (hA : 1 ≤ A) (hp : 1 < p)
    {X : ℤ → Set ℓ^∞(ℕ, ℝ)} (hXΓ : ∀ n, X n ⊆ Γ)
    (hsep : ∀ n, (X n).Pairwise fun x y => (2 : ℝ) ^ (-n) ≤ dist x y)
    (a : ℕ) (ha : A ≤ scale a) :
    (∑' q : {q : ℤ × ℓ^∞(ℕ, ℝ) // q.2 ∈ X q.1},
        ENNReal.ofReal (netBeta X A q.1.1 q.1.2 ^ p *
          Metric.diam (Γ ∩ Metric.closedBall q.1.2 (A * (2 : ℝ) ^ (-q.1.1))))) ≤
      ENNReal.ofReal (netBetaConstant a p) * μH[1] Γ := by
  have hA₀ : 0 < A := zero_lt_one.trans_le hA
  by_cases hH : μH[1] Γ = ⊤
  · rw [hH, ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr (netBetaConstant_pos a hp))]
    exact le_top
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun E => ?_
  have h := ENNReal.ofReal_le_ofReal (net_beta_finite_sum hΓ hH hA hp hXΓ hsep a ha E)
  rw [ENNReal.ofReal_mul (netBetaConstant_pos a hp).le, ENNReal.ofReal_toReal hH,
    ENNReal.ofReal_sum_of_nonneg (fun q _ => mul_nonneg
      (Real.rpow_nonneg (netBeta_nonneg X _ _ (ballRadius_pos hA₀ q.1.1).le) p)
      Metric.diam_nonneg)] at h
  exact h

/-- **Corollary `cor:ellinfty` of the paper: nets in `ℓ∞` without doubling.** For all `A ≥ 1`
and `p > 1` there is a constant `C > 0`, depending only on `A` and `p`, with the following
property. Let `Γ` be a connected subset of `ℓ∞` (bounded real sequences with the sup norm), and
for every integer `n` let `X n ⊆ Γ` be a set of points with mutual distances at least `2^(-n)`.
Then the sum, over all `n` and `x ∈ X n`, of `β^net(B)^p diam(Γ ∩ B)` for the ball
`B = B(x, A 2^(-n))` is at most `C H¹(Γ)`. Here `β^net(B)` (`netBeta`) is the `β`-number of David
and Schul for the net points `X (n + 1) ∩ B` and the geodesics of `ℓ∞` (`IsGeodesic`), and
`H¹(Γ)` is the one-dimensional Hausdorff measure of `Γ` in `ℓ∞`, for the Borel σ-algebra of
`ℓ∞`. The sum and the measure are taken in `[0, ∞]`.

David and Schul proved this for doubling curves and multiresolution families, that is, for nested
`2^(-n)`-nets `X n` of a compact connected `Γ` (their Corollary C; their proof uses `A ≥ 10`).
Here neither doubling, nor compactness of `Γ`, nor nesting or covering properties of the sets
`X n`, nor a lower bound on `A` beyond `A ≥ 1`, nor a restriction to small balls is needed. The
constant is `netBetaConstant a p` for the least integer `a ≥ 0` with `A ≤ (3/2)^a`. -/
theorem ell_infty_nets_without_doubling {A p : ℝ} (hA : 1 ≤ A) (hp : 1 < p) :
    ∃ C : ℝ, 0 < C ∧
      ∀ [MeasurableSpace ℓ^∞(ℕ, ℝ)] [BorelSpace ℓ^∞(ℕ, ℝ)] (Γ : Set ℓ^∞(ℕ, ℝ)),
        IsPreconnected Γ → ∀ X : ℤ → Set ℓ^∞(ℕ, ℝ), (∀ n, X n ⊆ Γ) →
          (∀ n, (X n).Pairwise fun x y => (2 : ℝ) ^ (-n) ≤ dist x y) →
          (∑' q : {q : ℤ × ℓ^∞(ℕ, ℝ) // q.2 ∈ X q.1},
            ENNReal.ofReal (netBeta X A q.1.1 q.1.2 ^ p *
              Metric.diam (Γ ∩ Metric.closedBall q.1.2 (A * (2 : ℝ) ^ (-q.1.1))))) ≤
            ENNReal.ofReal C * μH[1] Γ := by
  have hA₀ := zero_lt_one.trans_le hA
  let a := (roundUp A hA₀).toNat
  have ha : A ≤ scale a := (roundUp_spec A hA₀).2.trans
    (scale_strictMono.monotone (by dsimp [a]; rw [Int.ofNat_toNat]; exact le_max_left _ _))
  exact ⟨netBetaConstant a p, netBetaConstant_pos a hp,
    fun Γ hΓ X hXΓ hsep => net_beta_explicit hΓ hA hp hXΓ hsep a ha⟩

/-! ### Remark: `β^net` measures the triangle defects of the net points

The following lemmas are not used in the proof of the corollary. They show that `netBeta` is not
degenerate: it is at least a sixth of the minimum defect of any three net points in the ball,
divided by the radius. -/

/-- Three points of the real line have minimum defect `0`: one of them lies between the other
two. -/
private theorem real_between (u v w : ℝ) :
    |u - v| + |v - w| - |u - w| ≤ 0 ∨ |v - w| + |w - u| - |v - u| ≤ 0 ∨
      |w - u| + |u - v| - |w - v| ≤ 0 := by
  rcases le_total u v with h₁ | h₁ <;> rcases le_total v w with h₂ | h₂ <;>
    rcases le_total u w with h₃ | h₃ <;>
    simp only [abs_of_nonneg, abs_of_nonpos, sub_nonneg, sub_nonpos, h₁, h₂, h₃] <;>
    first | (left; linarith) | (right; left; linarith) | (right; right; linarith)

/-- Three points of a geodesic of `ℓ∞` have minimum defect `0`. -/
theorem minDefect_eq_zero_of_isGeodesic {L : Set ℓ^∞(ℕ, ℝ)} (hL : IsGeodesic L)
    {z₁ z₂ z₃ : ℓ^∞(ℕ, ℝ)} (h₁ : z₁ ∈ L) (h₂ : z₂ ∈ L) (h₃ : z₃ ∈ L) :
    minDefect z₁ z₂ z₃ = 0 := by
  obtain ⟨a, b, -, g, hg, rfl⟩ := hL
  obtain ⟨s₁, rfl⟩ := h₁
  obtain ⟨s₂, rfl⟩ := h₂
  obtain ⟨s₃, rfl⟩ := h₃
  refine le_antisymm ?_ (minDefect_nonneg _ _ _)
  unfold minDefect defect
  simp only [hg.dist_eq, Subtype.dist_eq, Real.dist_eq]
  rcases real_between (s₁ : ℝ) s₂ s₃ with h | h | h
  · exact (min_le_left _ _).trans h
  · exact (min_le_right _ _).trans ((min_le_left _ _).trans h)
  · exact (min_le_right _ _).trans ((min_le_right _ _).trans h)

/-- Moving three points by at most `t` each increases their minimum defect by at most `6t`. -/
theorem minDefect_le_of_dist_le {Y : Type*} [MetricSpace Y] {y₁ y₂ y₃ z₁ z₂ z₃ : Y} {t : ℝ}
    (h₁ : dist y₁ z₁ ≤ t) (h₂ : dist y₂ z₂ ≤ t) (h₃ : dist y₃ z₃ ≤ t) :
    minDefect y₁ y₂ y₃ ≤ minDefect z₁ z₂ z₃ + 6 * t := by
  have hd {u v u' v' : Y} (hu : dist u u' ≤ t) (hv : dist v v' ≤ t) :
      dist u v ≤ dist u' v' + 2 * t ∧ dist u' v' ≤ dist u v + 2 * t := by
    have h := dist_triangle4 u u' v' v
    have h' := dist_triangle4 u' u v v'
    rw [dist_comm v' v] at h
    rw [dist_comm u' u] at h'
    constructor <;> linarith
  have h₁₂ := hd h₁ h₂
  have h₂₃ := hd h₂ h₃
  have h₁₃ := hd h₁ h₃
  have h₂₁ := hd h₂ h₁
  have h₃₂ := hd h₃ h₂
  have h₃₁ := hd h₃ h₁
  unfold minDefect defect
  rw [← min_add_add_right, ← min_add_add_right]
  refine min_le_min ?_ (min_le_min ?_ ?_) <;> linarith

/-- **`β^net` is not degenerate.** Any three points `y₁, y₂, y₃` of `X (n + 1) ∩ B`, for the ball
`B = B(x, A 2^(-n))`, satisfy `∂_min(y₁, y₂, y₃) ≤ 6 β^net(B) · A 2^(-n)`: if all of them lie
within distance `t` of a geodesic, then moving them to points of the geodesic, which have minimum
defect `0`, changes their minimum defect by at most `6t`. -/
theorem minDefect_le_netBeta {X : ℤ → Set ℓ^∞(ℕ, ℝ)} {A : ℝ} {n : ℤ}
    {x y₁ y₂ y₃ : ℓ^∞(ℕ, ℝ)} (hs : 0 < A * (2 : ℝ) ^ (-n))
    (h₁ : y₁ ∈ X (n + 1) ∩ Metric.closedBall x (A * (2 : ℝ) ^ (-n)))
    (h₂ : y₂ ∈ X (n + 1) ∩ Metric.closedBall x (A * (2 : ℝ) ^ (-n)))
    (h₃ : y₃ ∈ X (n + 1) ∩ Metric.closedBall x (A * (2 : ℝ) ^ (-n))) :
    minDefect y₁ y₂ y₃ ≤ 6 * (netBeta X A n x * (A * (2 : ℝ) ^ (-n))) := by
  rw [netBeta, div_mul_cancel₀ _ hs.ne']
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  have : Nonempty {L : Set ℓ^∞(ℕ, ℝ) // IsGeodesic L} := ⟨⟨{x}, isGeodesic_singleton x⟩⟩
  obtain ⟨⟨L, hL⟩, hlt⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right
    (⨅ L : {L : Set ℓ^∞(ℕ, ℝ) // IsGeodesic L},
      ⨆ y : ↥(X (n + 1) ∩ Metric.closedBall x (A * (2 : ℝ) ^ (-n))),
        Metric.infDist (y : ℓ^∞(ℕ, ℝ)) L.1) (show 0 < δ / 6 by positivity))
  have hLne : L.Nonempty := by
    obtain ⟨a, b, hab, g, -, rfl⟩ := hL
    exact ⟨g ⟨a, le_rfl, hab⟩, mem_range_self _⟩
  have hbdd : BddAbove (range fun y : ↥(X (n + 1) ∩ Metric.closedBall x (A * (2 : ℝ) ^ (-n))) =>
      Metric.infDist (y : ℓ^∞(ℕ, ℝ)) L) := by
    refine ⟨A * (2 : ℝ) ^ (-n) + Metric.infDist x L, ?_⟩
    rintro _ ⟨y, rfl⟩
    have h := Metric.infDist_le_infDist_add_dist (s := L) (x := (y : ℓ^∞(ℕ, ℝ))) (y := x)
    linarith [Metric.mem_closedBall.mp y.2.2]
  have hy {y : ℓ^∞(ℕ, ℝ)} (hy : y ∈ X (n + 1) ∩ Metric.closedBall x (A * (2 : ℝ) ^ (-n))) :=
    (Metric.infDist_lt_iff hLne).mp ((le_ciSup hbdd ⟨y, hy⟩).trans_lt hlt)
  obtain ⟨z₁, hz₁, hd₁⟩ := hy h₁
  obtain ⟨z₂, hz₂, hd₂⟩ := hy h₂
  obtain ⟨z₃, hz₃, hd₃⟩ := hy h₃
  have h := minDefect_le_of_dist_le hd₁.le hd₂.le hd₃.le
  rw [minDefect_eq_zero_of_isGeodesic hL hz₁ hz₂ hz₃, zero_add] at h
  linarith

end DeterministicInsertion.Extension
