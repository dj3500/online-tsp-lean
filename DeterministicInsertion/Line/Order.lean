module

public import DeterministicInsertion.SeparatedParents

/-!
# The algorithm on the real line

Section `sec:side-intuition` and Remark `rem:line` of the paper explain the algorithm on the real
line `ℝ`. This file proves the claims made there for a `SideTree V ℝ`, that is, for the tree of
the algorithm on requests in `ℝ`, where the parent of a node may be any candidate of Step 1 and
the sides of the children of the root are arbitrary. The precise notions are:

* **Correct side** (`SideTree.CorrectSide`): a non-root node `p` lies on the correct side of its
  parent if `σ(p) = Right` exactly when `π(p) < p` on the line.
* **Block** of `u ∈ N_{j+1}` at level `j`: the nodes `p ∈ N_j` with `up_j(p) = u`, that is, `u`
  and its children with birth level `j` (Section `sec:alg-desc`).
* **Sorted**: the order `≺_k` is the order of the keys (`SideTree.key`) on `N_k`; it is sorted
  along the line if `p ≺ q ↔ p < q` for all `p, q ∈ N_k`.

On the line, the identity `x ↦ x` is a `0`-chart (`chartOn_real`), and the arguments of
Section `sec:side-intuition` are the case `e = 0` of the corresponding lemmas about charts.

Main results:

* `line_side_rule`, `SideTree.correctSide_child`: a non-root node that was placed on the correct
  side of its parent places each of its children on the correct side;
* `LevelTree.blocks_ordered_of_priority` (the oldest-parent argument of Figure `fig:oldest`) and
  `SideTree.blocks_ordered` (separation alone): blocks of different nodes never cross;
* `SideTree.children_opposite`: no node has two children born at the same level on the same side;
* `line_same_side`: the modified rule for the children of the root tests on which side of the
  root a point lies;
* `SideTree.level_sorted`, `SideTree.key_lt_iff_of_root`: if the children of the root lie on
  the correct side, then by downward induction over the levels every order `≺_k` is sorted;
* `LevelTree.key_lt_iff_of_leftmost`, `LevelTree.key_lt_iff_of_rightmost`: for the tree of the
  algorithm, this is the case if the root is the leftmost node; if it is the rightmost node,
  the orders are sorted in decreasing order.

The consequences for the tours of the algorithm and of its modification are in
`Line/Tours.lean`.
-/

@[expose] public section

namespace DeterministicInsertion

/-- On the real line, the identity is a `0`-chart: distances are differences of coordinates. -/
theorem chartOn_real : ChartOn (fun x : ℝ => x) Set.univ 0 := by
  intro x _ y _
  simp [Real.dist_eq]

/-- **The side rule on a line** (Section `sec:side-intuition`, "Why is the side rule natural?").
Let `a, c, x` be reals with `x ≠ c` and `d(c, x) ≤ d(a, c)`. Then `x` lies beyond `c` as seen
from `a` (that is, `a < c ↔ c < x`) if and only if `d(a, c) ≤ d(a, x)`.

Indeed, say `a < c`; then `a ≤ x ≤ 2c - a`, so `d(a, x) = x - a`, which is at least
`d(a, c) = c - a` exactly when `x > c`. This is Lemma `lem:side-rule` (`ChartOn.bit_correct`) for
the `0`-chart `x ↦ x`. -/
theorem line_side_rule {a c x : ℝ} (hcx : c ≠ x) (hnear : dist c x ≤ dist a c) :
    dist a c ≤ dist a x ↔ (a < c ↔ c < x) :=
  chartOn_real.bit_correct (Set.mem_univ a) (Set.mem_univ c) (Set.mem_univ x) le_rfl
    (by simpa using dist_pos.mpr hcx) hnear

/-- **The modified rule at the root** (Remark `rem:line`). For reals `ρ, z, x` with `z ≠ ρ` and
`x ≠ ρ`, the condition `d(z, x) < max {d(ρ, z), d(ρ, x)}` holds if and only if `z` and `x` lie on
the same side of `ρ`. Indeed, on the same side, `d(z, x) = |d(ρ, z) - d(ρ, x)|`, which is less
than the larger of the two distances since both are positive; on opposite sides,
`d(z, x) = d(ρ, z) + d(ρ, x)`, which is larger than both. -/
theorem line_same_side {ρ z x : ℝ} (hz : z ≠ ρ) (hx : x ≠ ρ) :
    dist z x < max (dist ρ z) (dist ρ x) ↔ (ρ < z ↔ ρ < x) := by
  simp only [Real.dist_eq, lt_max_iff]
  rcases lt_or_gt_of_ne hz with hz | hz <;> rcases lt_or_gt_of_ne hx with hx | hx
  · rw [abs_of_pos (sub_pos.mpr hz), abs_of_pos (sub_pos.mpr hx)]
    refine ⟨fun _ => ⟨fun h => absurd h (not_lt.mpr hz.le), fun h => absurd h (not_lt.mpr hx.le)⟩,
      fun _ => ?_⟩
    rcases le_total z x with h | h
    · exact Or.inl (by rw [abs_of_nonpos (by linarith)]; linarith)
    · exact Or.inr (by rw [abs_of_nonneg (by linarith)]; linarith)
  · rw [abs_of_pos (sub_pos.mpr hz), abs_of_neg (sub_neg.mpr hx),
      abs_of_neg (by linarith : z - x < 0)]
    refine ⟨fun h => ?_, fun h => absurd (h.mpr hx) (not_lt.mpr hz.le)⟩
    exfalso
    rcases h with h | h <;> linarith
  · rw [abs_of_neg (sub_neg.mpr hz), abs_of_pos (sub_pos.mpr hx),
      abs_of_pos (by linarith : 0 < z - x)]
    refine ⟨fun h => ?_, fun h => absurd (h.mp hz) (not_lt.mpr hx.le)⟩
    exfalso
    rcases h with h | h <;> linarith
  · rw [abs_of_neg (sub_neg.mpr hz), abs_of_neg (sub_neg.mpr hx)]
    refine ⟨fun _ => iff_of_true hz hx, fun _ => ?_⟩
    rcases le_total z x with h | h
    · exact Or.inr (by rw [abs_of_nonpos (by linarith)]; linarith)
    · exact Or.inl (by rw [abs_of_nonneg (by linarith)]; linarith)

/-- **Blocks do not cross: the oldest-parent argument** (Section `sec:side-intuition`, paragraph
"Blocks do not cross", and Figure `fig:oldest`). Let `p, q ∈ N_j`, and suppose that their blocks
are those of `u = up_j(p)` and `v = up_j(q)` with `u < v` on the line. Then `p < q`.

On the line this is Corollary `cor:parent-monotone` (`LevelTree.up_chart_mono`) for the `0`-chart
`x ↦ x`, which uses the priority rule; its proof (Lemma `lem:parent-mono`) is the argument of
Figure `fig:oldest`: if `u` is older, then `p ≤ u + R` and, by the priority rule,
`d(u, q) > R`, which together with `q ≥ v - R > u` forces `q > u + R ≥ p`, where `R = r_{j+1}`;
if `v` is older, the argument is symmetric. -/
theorem LevelTree.blocks_ordered_of_priority {V : Type*} (T : LevelTree V ℝ) {j : ℤ} {p q : V}
    (hp : T.At j p) (hq : T.At j q) (h : T.point (T.up j p) < T.point (T.up j q)) :
    T.point p < T.point q := by
  by_contra! hle
  exact (not_lt_of_ge (T.up_chart_mono chartOn_real (by simpa using scale_pos j) hq hp
    (Set.mem_univ _) (Set.mem_univ _) (Set.mem_univ _) (Set.mem_univ _) hle)) h

namespace SideTree

variable {V : Type*} (T : SideTree V ℝ)

/-- **Blocks do not cross: separation suffices** (Section `sec:side-intuition`, end of the
paragraph "Blocks do not cross"). Let `p, q ∈ N_j` with `up_j(p) < up_j(q)` on the line. Then
`p < q`. Here the parents may be any candidates of Step 1.

This is `SideTree.up_chart_mono_of_separated` for the `0`-chart `x ↦ x`. On the line, its proof
is the argument of the paper: if `q ≤ p`, then `u < v - R ≤ q ≤ p` for `u = up_j(p)`,
`v = up_j(q)`, and `R = r_{j+1}`, and since `u, q, p ∈ N_j` are more than `r_j` apart,
`p - u > 2 r_j > R ≥ d(u, p)`, a contradiction. -/
theorem blocks_ordered {j : ℤ} {p q : V} (hp : T.At j p) (hq : T.At j q)
    (h : T.point (T.up j p) < T.point (T.up j q)) : T.point p < T.point q := by
  by_contra! hle
  exact (not_lt_of_ge (T.up_chart_mono_of_separated chartOn_real (by simpa using scale_pos j)
    hq hp (Set.mem_univ _) (Set.mem_univ _) (Set.mem_univ _) (Set.mem_univ _) hle)) h

/-- A non-root node `p` lies on the **correct side** of its parent if its side records its
position on the line: `σ(p) = Right` if and only if `π(p) < p`. -/
def CorrectSide (p : V) : Prop := T.right p = true ↔ T.point (T.parent p) < T.point p

/-- **A node on the correct side places its children on the correct side** (Section
`sec:side-intuition`, "Why is the side rule natural?", and Remark `rem:line`). Let `c` be a
non-root node with parent `a` that lies on the correct side of `a`, and let `x` be a child of
`c`. Then `x` lies on the correct side of `c`.

By `child_dist_lt`, `d(c, x) < d(a, c)`. By `line_side_rule`, `x` lies beyond `c` as seen from
`a` exactly when `d(a, c) ≤ d(a, x)`, which is exactly when the side rule gives `σ(x) = σ(c)`.
Since `σ(c)` records on which side of `a` the node `c` lies, `σ(x)` records on which side of `c`
the node `x` lies. -/
theorem correctSide_child {x : V} (hx : x ≠ T.root) (hc : T.parent x ≠ T.root)
    (h : T.CorrectSide (T.parent x)) : T.CorrectSide x := by
  have hcx : T.point (T.parent x) ≠ T.point x := fun he => T.parent_ne hx (T.point_inj he)
  have hrule := line_side_rule hcx (T.child_dist_lt hx hc).le
  unfold CorrectSide at h ⊢
  rw [T.sign x hx hc]
  split_ifs with hd
  · exact h.trans (hrule.mp hd)
  · have hn : ¬ (T.point (T.parent (T.parent x)) < T.point (T.parent x) ↔
        T.point (T.parent x) < T.point x) := fun h' => hd (hrule.mpr h')
    cases hr : T.right (T.parent x)
    · rw [hr] at h
      simp only [Bool.not_false, true_iff]
      by_contra h''
      exact hn ⟨fun h' => (Bool.false_ne_true (h.mpr h')).elim, fun h' => absurd h' h''⟩
    · rw [hr] at h
      simp only [Bool.not_true, Bool.false_eq_true, false_iff]
      intro h''
      exact hn ⟨fun _ => h'', fun _ => h.mp rfl⟩

/-- If every child of the root lies on the correct side, then every non-root node does, by
induction along the tree (`correctSide_child`). -/
theorem correctSide_of_root
    (hroot : ∀ p, p ≠ T.root → T.parent p = T.root → T.CorrectSide p) :
    ∀ p, p ≠ T.root → T.CorrectSide p := by
  refine T.parent_induction (P := fun p => p ≠ T.root → T.CorrectSide p)
    (fun h => (h rfl).elim) ?_
  intro p hp ih _
  by_cases ha : T.parent p = T.root
  · exact hroot p hp ha
  · exact T.correctSide_child hp ha (ih ha)

/-- **No node has two children born at the same level on the same side** (Remark `rem:line`).
Two distinct children `x, y` of a node `c` with the same birth level `k` lie on opposite sides
of `c` on the line. Indeed, they are more than `r_k` apart by separation, but both are at
distance between `r_k` and `r_{k+1} = 3/2 r_k` from `c` (Lemma `lem:invariants`(b)); on the same
side of `c` they would be less than `r_k / 2` apart. This is Lemma `lem:one-child`
(`ChartOn.single_child_on_side`) for the `0`-chart `x ↦ x`. -/
theorem children_opposite {x y : V} (hx : x ≠ T.root) (hy : y ≠ T.root) (hxy : x ≠ y)
    (hpar : T.parent x = T.parent y) (hb : T.birth x = T.birth y) :
    ¬ (T.point (T.parent x) < T.point x ↔ T.point (T.parent x) < T.point y) := by
  obtain ⟨-, -, hxl, hxh, -⟩ := T.edge x hx
  obtain ⟨-, -, hyl, hyh, -⟩ := T.edge y hy
  rw [← hpar, ← hb] at hyl hyh
  have hsep := T.separated (T.birth x) x y hxy (Or.inr le_rfl) (Or.inr hb.le)
  refine chartOn_real.single_child_on_side (Set.mem_univ _) (Set.mem_univ _) (Set.mem_univ _)
    ?_ ⟨hxl, hxh⟩ ⟨hyl, hyh⟩ hsep
  rw [scale_succ]
  linarith [scale_pos (T.birth x)]

/-- **Blocks are sorted.** Suppose that every non-root node lies on the correct side of its
parent. Let `p, q ∈ N_k` lie in the same block, that is, `up_k(p) = up_k(q) = c`, and let
`p < q` on the line. Then `p ≺ q`.

If `p = c`, then `q` is a child of `c` to the right of `c`, so `σ(q) = Right` and `c ≺ q` by the
definition of the block (`key_child_lt_iff`). If `q = c`, then symmetrically `σ(p) = Left`. If
both are children of `c` with birth level `k`, then they lie on opposite sides of `c`
(`children_opposite`), so `p < c < q`, `σ(p) = Left`, `σ(q) = Right`, and `p ≺ c ≺ q`. -/
theorem block_sorted (hc : ∀ p, p ≠ T.root → T.CorrectSide p) {k : ℤ} {p q : V}
    (hp : T.At k p) (hq : T.At k q) (hup : T.up k p = T.up k q) (h : T.point p < T.point q) :
    T.key p < T.key q := by
  have hpq : p ≠ q := fun he => lt_irrefl _ (he ▸ h)
  by_cases hpc : T.up k p = p
  · have hqc : T.up k q ≠ q := fun he => hpq (hpc.symm.trans (hup.trans he))
    obtain ⟨hqr, -, hqpar⟩ := T.child_of_up_ne hq hqc
    have hpar : T.parent q = p := hqpar.trans (hup.symm.trans hpc)
    have hr : T.right q = true := (hc q hqr).mpr (by rw [hpar]; exact h)
    rw [← hpar]
    exact (T.key_child_lt_iff hqr).1.mpr hr
  · obtain ⟨hpr, hpb, hppar⟩ := T.child_of_up_ne hp hpc
    by_cases hqc : T.up k q = q
    · have hpar : T.parent p = q := hppar.trans (hup.trans hqc)
      have hr : T.right p = false := by
        have h' : T.right p = true ↔ T.point (T.parent p) < T.point p := hc p hpr
        rw [hpar] at h'
        simpa [not_lt.mpr h.le] using h'
      rw [← hpar]
      exact (T.key_child_lt_iff hpr).2.mpr hr
    · obtain ⟨hqr, hqb, hqpar⟩ := T.child_of_up_ne hq hqc
      have hpar : T.parent p = T.parent q := hppar.trans (hup.trans hqpar.symm)
      have hopp := T.children_opposite hpr hqr hpq hpar (hpb.trans hqb.symm)
      have hne : T.point p ≠ T.point (T.parent p) := fun he =>
        T.parent_ne hpr (T.point_inj he).symm
      have hcp : T.point p < T.point (T.parent p) := by
        rcases lt_or_gt_of_ne hne with h' | h'
        · exact h'
        · exact absurd ⟨fun _ => h'.trans h, fun _ => h'⟩ hopp
      have hcq : T.point (T.parent p) < T.point q := by
        by_contra h'
        exact hopp ⟨fun h'' => absurd h'' (not_lt.mpr hcp.le), fun h'' => absurd h'' h'⟩
      have hrp : T.right p = false := by
        have h' : T.right p = true ↔ T.point (T.parent p) < T.point p := hc p hpr
        simpa [not_lt.mpr hcp.le] using h'
      have hrq : T.right q = true := (hc q hqr).mpr (by rw [← hpar]; exact hcq)
      calc T.key p < T.key (T.parent p) := (T.key_child_lt_iff hpr).2.mpr hrp
        _ = T.key (T.parent q) := by rw [hpar]
        _ < T.key q := (T.key_child_lt_iff hqr).1.mpr hrq

/-- **Every order `≺_k` is sorted along the line** (Remark `rem:line`, "by downward induction
over the levels"). Suppose that every non-root node lies on the correct side of its parent.
Then for every level `k` and all `p, q ∈ N_k` with `p < q` on the line, `p ≺ q`.

Let `K ≥ k` be a level above all birth levels, so that `N_K = {ρ}`, where there is nothing to
prove. For the step from level `j + 1` to level `j`, let `u = up_j(p)` and `v = up_j(q)`. If
`u = v`, then `p` and `q` lie in the same block, and `block_sorted` applies. Otherwise
`u < v` on the line, since blocks do not cross (`blocks_ordered`), so `u ≺ v` by the induction
hypothesis, and `p ≺ q` by Lemma `lem:refinement`(a) (`up_lt_lifts`). -/
theorem level_sorted [Finite V] (hc : ∀ p, p ≠ T.root → T.CorrectSide p) (k : ℤ) {p q : V}
    (hp : T.At k p) (hq : T.At k q) (h : T.point p < T.point q) : T.key p < T.key q := by
  obtain ⟨B, hB⟩ := (Set.finite_range T.birth).bddAbove
  have htop : ∀ x, T.At (max k (B + 1)) x → x = T.root := by
    intro x hx
    rcases hx with hx | hx
    · exact hx
    · have := hB ⟨x, rfl⟩
      omega
  have hstep : ∀ n : ℕ, ∀ p q, T.At (max k (B + 1) - n) p → T.At (max k (B + 1) - n) q →
      T.point p < T.point q → T.key p < T.key q := by
    intro n
    induction n with
    | zero =>
      intro p q hp hq h
      simp only [CharP.cast_eq_zero, sub_zero] at hp hq
      rw [htop p hp, htop q hq] at h
      exact absurd h (lt_irrefl _)
    | succ n ih =>
      intro p q hp hq h
      have hk : max k (B + 1) - ((n + 1 : ℕ) : ℤ) + 1 = max k (B + 1) - n := by push_cast; ring
      by_cases hup : T.up (max k (B + 1) - ((n + 1 : ℕ) : ℤ)) p =
          T.up (max k (B + 1) - ((n + 1 : ℕ) : ℤ)) q
      · exact T.block_sorted hc hp hq hup h
      · refine T.up_lt_lifts hp hq (ih _ _ (hk ▸ T.up_at hp) (hk ▸ T.up_at hq) ?_)
        rcases lt_or_gt_of_ne (fun he => hup (T.point_inj he)) with h' | h'
        · exact h'
        · exact absurd (T.blocks_ordered hq hp h') (not_lt_of_ge h.le)
  have hn : k = max k (B + 1) - ((max k (B + 1) - k).toNat : ℕ) := by omega
  rw [hn] at hp hq
  exact hstep _ p q hp hq h

/-- **The tour order is the order on the line** if every non-root node lies on the correct side
of its parent: `p ≺ q ↔ p < q` for all nodes (`level_sorted` at a level where both are
present, together with the injectivity of the keys and of the points). -/
theorem key_lt_iff [Finite V] (hc : ∀ p, p ≠ T.root → T.CorrectSide p) (p q : V) :
    T.key p < T.key q ↔ T.point p < T.point q := by
  have hp : T.At (min (T.birth p) (T.birth q)) p := Or.inr (min_le_left _ _)
  have hq : T.At (min (T.birth p) (T.birth q)) q := Or.inr (min_le_right _ _)
  refine ⟨fun h => ?_, T.level_sorted hc _ hp hq⟩
  have hne : T.point p ≠ T.point q := fun he => lt_irrefl _ (T.point_inj he ▸ h)
  rcases lt_or_gt_of_ne hne with h' | h'
  · exact h'
  · exact absurd (T.level_sorted hc _ hq hp h') (not_lt_of_ge h.le)

/-- **Sorted along the line** (Remark `rem:line`). If every child of the root lies on the
correct side of the root, then every non-root node lies on the correct side of its parent
(`correctSide_of_root`), and the tour order is the order on the line (`key_lt_iff`). -/
theorem key_lt_iff_of_root [Finite V]
    (hroot : ∀ p, p ≠ T.root → T.parent p = T.root → T.CorrectSide p) (p q : V) :
    T.key p < T.key q ↔ T.point p < T.point q :=
  T.key_lt_iff (T.correctSide_of_root hroot) p q

/-- The mirror image `x ↦ -x` of a tree on the line: the same tree, with the same sides and
keys. The algorithm uses only distances, which do not change. -/
def reflect : SideTree V ℝ :=
  { T with
    point := fun p => -T.point p
    edge := fun p hp => by simpa only [dist_neg_neg] using T.edge p hp
    sign := fun p hp ha => by simpa only [dist_neg_neg] using T.sign p hp ha
    separated := fun j p q hpq hp hq => by
      simpa only [dist_neg_neg] using T.separated j p q hpq hp hq }

/-- In the mirror image, the correct side is the opposite one: `σ(p) = Right` if and only if
`p < π(p)` on the original line. -/
theorem reflect_correctSide (p : V) :
    T.reflect.CorrectSide p ↔ (T.right p = true ↔ T.point p < T.point (T.parent p)) := by
  simp only [CorrectSide, reflect, neg_lt_neg_iff]

/-- **Sorted in decreasing order.** If every child `p` of the root lies on the opposite side,
that is, `σ(p) = Right` exactly when `p < ρ`, then the tour order is the reverse of the order
on the line: `key_lt_iff_of_root` for the mirror image `reflect`. -/
theorem key_lt_iff_of_root_reflect [Finite V]
    (hroot : ∀ p, p ≠ T.root → T.parent p = T.root →
      (T.right p = true ↔ T.point p < T.point T.root)) (p q : V) :
    T.key p < T.key q ↔ T.point q < T.point p := by
  have h := T.reflect.key_lt_iff_of_root (fun p hp ha => by
    rw [reflect_correctSide]
    change T.parent p = T.root at ha
    rw [ha]
    exact hroot p hp ha) p q
  change T.key p < T.key q ↔ -T.point p < -T.point q at h
  simpa only [neg_lt_neg_iff] using h

end SideTree

/-- **The algorithm sorts the line if the root is the leftmost node.** In the tree of the
algorithm, every child of the root is placed on the right (Step 2). If the root lies to the left
of all other nodes, this is the correct side, and `SideTree.key_lt_iff_of_root` applies: the
tour order is the order on the line. -/
theorem LevelTree.key_lt_iff_of_leftmost {V : Type*} [Finite V] (T : LevelTree V ℝ)
    (hleft : ∀ p, p ≠ T.root → T.point T.root < T.point p) (p q : V) :
    T.key p < T.key q ↔ T.point p < T.point q :=
  T.toSideTree.key_lt_iff_of_root (fun u hu ha => by
    change T.right u = true ↔ T.point (T.parent u) < T.point u
    change T.parent u = T.root at ha
    rw [T.right_of_parent_root hu ha, ha]
    exact iff_of_true rfl (hleft u hu)) p q

/-- **The algorithm sorts the line in decreasing order if the root is the rightmost node.** Every
child of the root is placed on the right but lies to the left of the root, so in the mirror image
`x ↦ -x` every child of the root lies on the correct side
(`SideTree.key_lt_iff_of_root_reflect`): the tour order is the reverse of the order on the
line. -/
theorem LevelTree.key_lt_iff_of_rightmost {V : Type*} [Finite V] (T : LevelTree V ℝ)
    (hright : ∀ p, p ≠ T.root → T.point p < T.point T.root) (p q : V) :
    T.key p < T.key q ↔ T.point q < T.point p :=
  T.toSideTree.key_lt_iff_of_root_reflect (fun u hu ha => by
    change T.right u = true ↔ T.point u < T.point T.root
    rw [T.right_of_parent_root hu ha]
    exact iff_of_true rfl (hright u hu)) p q

end DeterministicInsertion
