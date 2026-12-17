module

public import DeterministicInsertion.Line.Order
public import DeterministicInsertion.Line.Modified
public import DeterministicInsertion.Online

/-!
# Sorted tours on the line

This file draws the consequences of `Line/Order.lean` for the tours of the algorithm and of the
modified algorithm of Remark `rem:line`, on requests in the real line `ℝ`. A tour is *sorted* if
it visits the requests in increasing order (`List.Pairwise (· < ·)`), or in decreasing order; as
a cyclic tour, a sorted tour is optimal (`listCycleLength_le_of_sorted`).

* The algorithm, distinct requests (`Runs`): if the first request is the leftmost point, the
  tour is sorted in increasing order (`Runs.sorted_of_leftmost`); if it is the rightmost point,
  in decreasing order (`Runs.sorted_of_rightmost`). In both cases the tour is optimal.
  This is the claim at the start of Section `sec:array` ("on a line it sorts the points if the
  first request is the leftmost one").
* The algorithm with repeated requests (`onlineTour`): the same, with copies of a request next
  to each other (`onlineTour_sorted_of_leftmost`, `onlineTour_sorted_of_rightmost`).
* The modified algorithm (`RunsMod`): the tour is sorted, in increasing order if the second
  request `x₂` lies to the right of the first request `ρ`, and in decreasing order otherwise,
  and it is optimal (`RunsMod.sorted`).
-/

@[expose] public section

namespace DeterministicInsertion

section Lengths

variable {α : Type*} [MetricSpace α]

private theorem pathFrom_append_single (a b : α) (l : List α) :
    pathFrom a (l ++ [b]) = pathFrom a l + dist (l.getLastD a) b := by
  induction l generalizing a with
  | nil => simp [pathFrom]
  | cons x l ih => simp only [List.cons_append, pathFrom, ih, List.getLastD_cons, add_assoc]

/-- A closed tour through two points `x` and `y` has length at least `2 d(x, y)`: the tour
`[x, y]` or the tour `[y, x]` is obtained from it by deleting points, which does not increase
the length (`listCycleLength_sublist`), and it has length `2 d(x, y)`. -/
theorem two_mul_dist_le_listCycleLength {x y : α} {t : List α} (hx : x ∈ t) (hy : y ∈ t) :
    2 * dist x y ≤ listCycleLength t := by
  have hpair (a b : α) : listCycleLength [a, b] = 2 * dist a b := by
    simp only [listCycleLength, List.cons_append, List.nil_append, pathFrom, dist_comm b a]
    ring
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hx
  rcases List.mem_append.mp hy with hy | hy
  · have hsub : [y, x].Sublist (l₁ ++ x :: l₂) :=
      List.Sublist.append (List.singleton_sublist.mpr hy) (List.singleton_sublist.mpr
        List.mem_cons_self)
    rw [dist_comm, ← hpair]
    exact listCycleLength_sublist hsub
  · rcases List.mem_cons.mp hy with rfl | hy
    · rw [dist_self, mul_zero]
      exact listCycleLength_sublist (List.nil_sublist _)
    · have hsub : [x, y].Sublist (l₁ ++ x :: l₂) :=
        List.sublist_append_of_sublist_right (List.cons_sublist_cons.mpr
          (List.singleton_sublist.mpr hy))
      rw [← hpair]
      exact listCycleLength_sublist hsub

end Lengths

/-- On the line, a path through `a = x₀ ≤ x₁ ≤ ... ≤ xₙ` has length `xₙ - x₀`. -/
theorem pathFrom_of_sorted {a : ℝ} {l : List ℝ} (hl : (a :: l).Pairwise (· ≤ ·)) :
    pathFrom a l = l.getLastD a - a := by
  induction l generalizing a with
  | nil => simp [pathFrom]
  | cons b l ih =>
    obtain ⟨hab, hl'⟩ := List.pairwise_cons.mp hl
    rw [pathFrom, ih hl', List.getLastD_cons, Real.dist_eq,
      abs_of_nonpos (sub_nonpos.mpr (hab b List.mem_cons_self))]
    ring

/-- On the line, a tour that visits `x₀ ≤ x₁ ≤ ... ≤ xₙ` in this order and returns to `x₀` has
length `2 (xₙ - x₀)`. -/
theorem listCycleLength_of_sorted {a : ℝ} {l : List ℝ} (hl : (a :: l).Pairwise (· ≤ ·)) :
    listCycleLength (a :: l) = 2 * (l.getLastD a - a) := by
  have hlast : a ≤ l.getLastD a := by
    rcases List.mem_cons.mp (List.getLastD_mem_cons (l := l) (a := a)) with h | h
    · rw [h]
    · exact List.rel_of_pairwise_cons hl h
  change pathFrom a (l ++ [a]) = _
  rw [pathFrom_append_single, pathFrom_of_sorted hl, Real.dist_eq,
    abs_of_nonneg (sub_nonneg.mpr hlast)]
  ring

/-- **A sorted tour on the line is optimal.** If a tour `l` of points of `ℝ` visits them in
non-decreasing order, then every tour `t` through the same points is at least as long: `l` has
length twice the distance between its first and its last point (`listCycleLength_of_sorted`),
and every closed tour through these two points is at least that long
(`two_mul_dist_le_listCycleLength`). -/
theorem listCycleLength_le_of_sorted {l t : List ℝ} (hl : l.Pairwise (· ≤ ·))
    (ht : ∀ x ∈ l, x ∈ t) : listCycleLength l ≤ listCycleLength t := by
  cases l with
  | nil => exact listCycleLength_sublist (List.nil_sublist t)
  | cons a l =>
    rw [listCycleLength_of_sorted hl]
    have hlast : a ≤ l.getLastD a := by
      rcases List.mem_cons.mp (List.getLastD_mem_cons (l := l) (a := a)) with h | h
      · rw [h]
      · exact List.rel_of_pairwise_cons hl h
    have h := two_mul_dist_le_listCycleLength (ht a List.mem_cons_self)
      (ht _ List.getLastD_mem_cons)
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hlast)] at h
    linarith

/-- A tour of points of `ℝ` in non-increasing order is optimal as well: it is the mirror image
`x ↦ -x` of a tour in non-decreasing order, and the mirror image preserves lengths. -/
theorem listCycleLength_le_of_sorted_ge {l t : List ℝ} (hl : l.Pairwise (· ≥ ·))
    (ht : ∀ x ∈ l, x ∈ t) : listCycleLength l ≤ listCycleLength t := by
  have hneg (u : List ℝ) : listCycleLength (u.map fun x => -x) = listCycleLength u :=
    listCycleLength_map_isometricOn _ u fun p _ q _ => dist_neg_neg p q
  rw [← hneg l, ← hneg t]
  refine listCycleLength_le_of_sorted (List.pairwise_map.mpr (hl.imp fun h => neg_le_neg h)) ?_
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  exact List.mem_map.mpr ⟨y, ht y hy, rfl⟩

/-- The tour of a state lists its entries in tour order. If the tour order of any two entries
implies a relation `R` between their points, then the tour is `R`-sorted. -/
theorem State.tour_pairwise {α : Type*} {s : State α} (hs : s.entries.Pairwise Entry.before)
    {R : α → α → Prop} (hR : ∀ p ∈ s.entries, ∀ q ∈ s.entries, p.before q → R p.point q.point) :
    s.tour.Pairwise R :=
  List.pairwise_map.mpr (hs.imp_of_mem fun hp hq h => hR _ hp _ hq h)

section Algorithm

variable {xs : List ℝ} {s : State ℝ}

/-- The root of the state is the first request. -/
theorem Runs.head {α : Type*} [MetricSpace α] {xs : List α} {s : State α} (h : Runs xs s) :
    xs.head? = some s.first := by
  induction h with
  | first => rfl
  | next _ _ ih =>
    rw [List.head?_append, ih]
    rfl

/-- The tree of a run of the algorithm on the line (`Runs.levelTree`, with the requests as
points). -/
noncomputable def Runs.lineTree (h : Runs xs s) : LevelTree s.Node ℝ :=
  h.levelTree (fun p => p.val.point) fun _ _ => rfl

theorem Runs.lineTree_point_mem (h : Runs xs s) (u : s.Node) : h.lineTree.point u ∈ xs :=
  h.perm.mem_iff.mp (List.mem_map.mpr ⟨u.val, State.mem_records.mp u.2, rfl⟩)

/-- **The tour order is the order on the line if the first request is the leftmost one**
(`LevelTree.key_lt_iff_of_leftmost`). -/
theorem Runs.before_iff_of_leftmost (h : Runs xs s) (hleft : ∀ x ∈ xs, s.first ≤ x)
    {p q : Entry ℝ} (hp : p ∈ s.entries) (hq : q ∈ s.entries) :
    p.before q ↔ p.point < q.point := by
  refine h.lineTree.key_lt_iff_of_leftmost (fun u hu => ?_) ⟨p, State.mem_records.mpr hp⟩
    ⟨q, State.mem_records.mpr hq⟩
  have hne : h.lineTree.point u ≠ s.first := fun he => hu (h.lineTree.point_inj he)
  exact lt_of_le_of_ne (hleft _ (h.lineTree_point_mem u)) hne.symm

/-- **The tour order is the reverse of the order on the line if the first request is the
rightmost one** (`LevelTree.key_lt_iff_of_rightmost`). -/
theorem Runs.before_iff_of_rightmost (h : Runs xs s) (hright : ∀ x ∈ xs, x ≤ s.first)
    {p q : Entry ℝ} (hp : p ∈ s.entries) (hq : q ∈ s.entries) :
    p.before q ↔ q.point < p.point := by
  refine h.lineTree.key_lt_iff_of_rightmost (fun u hu => ?_) ⟨p, State.mem_records.mpr hp⟩
    ⟨q, State.mem_records.mpr hq⟩
  have hne : h.lineTree.point u ≠ s.first := fun he => hu (h.lineTree.point_inj he)
  exact lt_of_le_of_ne (hright _ (h.lineTree_point_mem u)) hne

/-- **The algorithm sorts the line if the first request is the leftmost one** (Section
`sec:array`, by the argument of Remark `rem:line`). For distinct requests `ρ, x₂, ..., xₙ` in
`ℝ` with `ρ ≤ xᵢ` for all `i`, the tour visits the requests in increasing order, and it is
optimal: no tour through the requests is shorter. -/
theorem Runs.sorted_of_leftmost {ρ : ℝ} {rest : List ℝ} (h : Runs (ρ :: rest) s)
    (hleft : ∀ x ∈ rest, ρ ≤ x) :
    s.tour.Pairwise (· < ·) ∧
      ∀ t : List ℝ, t.Perm (ρ :: rest) → listCycleLength s.tour ≤ listCycleLength t := by
  have hρ : s.first = ρ := (Option.some.inj h.head).symm
  have hleft' : ∀ x ∈ ρ :: rest, s.first ≤ x := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hρ.le
    · exact hρ ▸ hleft x hx
  have hs : s.tour.Pairwise (· < ·) :=
    State.tour_pairwise h.ordered fun p hp q hq hpq =>
      (h.before_iff_of_leftmost hleft' hp hq).mp hpq
  exact ⟨hs, fun t ht => listCycleLength_le_of_sorted (hs.imp le_of_lt) fun x hx =>
    ht.mem_iff.mpr (h.perm.mem_iff.mp hx)⟩

/-- **The algorithm sorts the line in decreasing order if the first request is the rightmost
one.** For distinct requests `ρ, x₂, ..., xₙ` in `ℝ` with `xᵢ ≤ ρ` for all `i`, the tour visits
the requests in decreasing order, and it is optimal. -/
theorem Runs.sorted_of_rightmost {ρ : ℝ} {rest : List ℝ} (h : Runs (ρ :: rest) s)
    (hright : ∀ x ∈ rest, x ≤ ρ) :
    s.tour.Pairwise (· > ·) ∧
      ∀ t : List ℝ, t.Perm (ρ :: rest) → listCycleLength s.tour ≤ listCycleLength t := by
  have hρ : s.first = ρ := (Option.some.inj h.head).symm
  have hright' : ∀ x ∈ ρ :: rest, x ≤ s.first := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hρ.ge
    · exact hρ ▸ hright x hx
  have hs : s.tour.Pairwise (· > ·) :=
    State.tour_pairwise h.ordered fun p hp q hq hpq =>
      (h.before_iff_of_rightmost hright' hp hq).mp hpq
  exact ⟨hs, fun t ht => listCycleLength_le_of_sorted_ge (hs.imp le_of_lt) fun x hx =>
    ht.mem_iff.mpr (h.perm.mem_iff.mp hx)⟩

/-- The tour with repeated requests keeps copies of a request next to each other, so it is
sorted (non-strictly) if the tour of the distinct requests is sorted. -/
theorem expand_pairwise [DecidableEq ℝ] {R R' : ℝ → ℝ → Prop} {arrivals l : List ℝ}
    (hl : l.Pairwise R) (hR : ∀ a b, R a b → R' a b) (hrefl : ∀ a, R' a a) :
    (expand arrivals l).Pairwise R' := by
  unfold expand
  refine List.pairwise_flatMap.mpr ⟨fun a _ => List.pairwise_replicate.mpr (Or.inr (hrefl a)),
    hl.imp fun hab x hx y hy => ?_⟩
  rw [List.eq_of_mem_replicate hx, List.eq_of_mem_replicate hy]
  exact hR _ _ hab

theorem RunsWithCopies.head {α : Type*} [MetricSpace α] [DecidableEq α] {xs ds : List α}
    {s : State α} (h : RunsWithCopies xs ds s) : xs.head? = some s.first := by
  induction h with
  | first => rfl
  | duplicate _ _ ih =>
    rw [List.head?_append, ih]
    rfl
  | fresh _ _ ih =>
    rw [List.head?_append, ih]
    rfl

/-- **The online algorithm sorts the line if the first request is the leftmost one**, also with
repeated requests: the tour of `x₁ = ρ, x₂, ..., xₙ` with `ρ ≤ xᵢ` visits the requests in
non-decreasing order, and it is optimal. (The statement holds for every instance of
`DecidableEq ℝ`, in particular for `Classical.decEq ℝ`, which the algorithm of the main theorem
`OnlineTSP.exists_constant_competitive_online_tsp` uses.) -/
theorem onlineTour_sorted_of_leftmost [DecidableEq ℝ] {ρ : ℝ} {rest : List ℝ}
    (hleft : ∀ x ∈ rest, ρ ≤ x) :
    (onlineTour (ρ :: rest)).Pairwise (· ≤ ·) ∧
      ∀ t : List ℝ, t.Perm (ρ :: rest) →
        listCycleLength (onlineTour (ρ :: rest)) ≤ listCycleLength t := by
  obtain ⟨ds, s, hs⟩ := RunsWithCopies.exists (List.cons_ne_nil ρ rest)
  have hρ : s.first = ρ := (Option.some.inj hs.head).symm
  obtain ⟨d, ds', rfl⟩ : ∃ d ds', ds = d :: ds' := List.exists_cons_of_ne_nil fun he => by
    simpa [he] using hs.distinct.head
  have hd : d = ρ := Option.some.inj (hs.distinct.head.trans (congrArg some hρ))
  subst hd
  have hsorted := (hs.distinct.sorted_of_leftmost fun x hx => by
    have hx' := (hs.mem_support x).mp (List.mem_cons_of_mem _ hx)
    rcases List.mem_cons.mp hx' with rfl | hx'
    · exact le_rfl
    · exact hleft x hx').1
  have hexp : (onlineTour (d :: rest)).Pairwise (· ≤ ·) := by
    rw [hs.tour]
    exact expand_pairwise hsorted (fun _ _ h => h.le) fun a => le_rfl
  exact ⟨hexp, fun t ht => listCycleLength_le_of_sorted hexp fun x hx =>
    ht.mem_iff.mpr ((onlineTour_perm _).mem_iff.mp hx)⟩

/-- **The online algorithm sorts the line in decreasing order if the first request is the
rightmost one**, also with repeated requests, and its tour is optimal. -/
theorem onlineTour_sorted_of_rightmost [DecidableEq ℝ] {ρ : ℝ} {rest : List ℝ}
    (hright : ∀ x ∈ rest, x ≤ ρ) :
    (onlineTour (ρ :: rest)).Pairwise (· ≥ ·) ∧
      ∀ t : List ℝ, t.Perm (ρ :: rest) →
        listCycleLength (onlineTour (ρ :: rest)) ≤ listCycleLength t := by
  obtain ⟨ds, s, hs⟩ := RunsWithCopies.exists (List.cons_ne_nil ρ rest)
  have hρ : s.first = ρ := (Option.some.inj hs.head).symm
  obtain ⟨d, ds', rfl⟩ : ∃ d ds', ds = d :: ds' := List.exists_cons_of_ne_nil fun he => by
    simpa [he] using hs.distinct.head
  have hd : d = ρ := Option.some.inj (hs.distinct.head.trans (congrArg some hρ))
  subst hd
  have hsorted := (hs.distinct.sorted_of_rightmost fun x hx => by
    have hx' := (hs.mem_support x).mp (List.mem_cons_of_mem _ hx)
    rcases List.mem_cons.mp hx' with rfl | hx'
    · exact le_rfl
    · exact hright x hx').1
  have hexp : (onlineTour (d :: rest)).Pairwise (· ≥ ·) := by
    rw [hs.tour]
    exact expand_pairwise hsorted (fun _ _ h => h.le) fun a => le_rfl
  exact ⟨hexp, fun t ht => listCycleLength_le_of_sorted_ge hexp fun x hx =>
    ht.mem_iff.mpr ((onlineTour_perm _).mem_iff.mp hx)⟩

end Algorithm

section Modified

variable {z : ℝ} {xs : List ℝ} {s : State ℝ}

/-- **The modified rule places the children of the root on the side of the reference point.**
A child `p` of the root `ρ` gets the side `Right` if and only if `p` lies on the same side of
`ρ` as the reference point `z ≠ ρ` (`line_same_side`). -/
theorem RunsModWith.right_of_root_iff (h : RunsModWith z xs s) (hz : z ≠ s.first)
    {u : s.Node} (hu : u ≠ h.sideTree.root) (ha : h.sideTree.parent u = h.sideTree.root) :
    h.sideTree.right u = true ↔ (s.first < z ↔ s.first < h.sideTree.point u) := by
  rw [h.sideTree_right_of_root hu ha]
  exact line_same_side hz fun he => hu (h.sideTree.point_inj he)

/-- **The modified algorithm sorts the line** (Remark `rem:line`), if the reference point `z`
lies to the right of the root: then every child of the root lies on the correct side, and the
tour order is the order on the line (`SideTree.key_lt_iff_of_root`). -/
theorem RunsModWith.before_iff_of_lt (h : RunsModWith z xs s) (hz : s.first < z)
    {p q : Entry ℝ} (hp : p ∈ s.entries) (hq : q ∈ s.entries) :
    p.before q ↔ p.point < q.point := by
  refine h.sideTree.key_lt_iff_of_root (fun u hu ha => ?_) ⟨p, State.mem_records.mpr hp⟩
    ⟨q, State.mem_records.mpr hq⟩
  unfold SideTree.CorrectSide
  rw [h.right_of_root_iff hz.ne' hu ha, ha]
  exact iff_true_left hz

/-- **The modified algorithm sorts the line in decreasing order** if the reference point `z`
lies to the left of the root: then every child `p` of the root gets the side `Right` exactly
when `p < ρ`, and the tour order is the reverse of the order on the line
(`SideTree.key_lt_iff_of_root_reflect`). -/
theorem RunsModWith.before_iff_of_gt (h : RunsModWith z xs s) (hz : z < s.first)
    {p q : Entry ℝ} (hp : p ∈ s.entries) (hq : q ∈ s.entries) :
    p.before q ↔ q.point < p.point := by
  refine h.sideTree.key_lt_iff_of_root_reflect (fun u hu ha => ?_) ⟨p, State.mem_records.mpr hp⟩
    ⟨q, State.mem_records.mpr hq⟩
  have hne : h.sideTree.point u ≠ s.first := fun he => hu (h.sideTree.point_inj he)
  rw [h.right_of_root_iff hz.ne hu ha]
  change _ ↔ h.sideTree.point u < s.first
  rw [iff_false_left (not_lt.mpr hz.le), not_lt]
  exact ⟨fun h' => lt_of_le_of_ne h' hne, le_of_lt⟩

/-- **The modified algorithm of Remark `rem:line` sorts the line and is optimal.** Let
`ρ, x₂, x₃, ..., xₙ` be distinct requests in `ℝ`, with `x₂` the second request. The tour of the
modified algorithm visits the requests in increasing order if `ρ < x₂`, and in decreasing order
if `x₂ < ρ`. In both cases it is optimal: no tour through the requests is shorter. -/
theorem RunsMod.sorted {ρ x₂ : ℝ} {rest : List ℝ} (h : RunsMod (ρ :: x₂ :: rest) s) :
    (ρ < x₂ → s.tour.Pairwise (· < ·)) ∧ (x₂ < ρ → s.tour.Pairwise (· > ·)) ∧
      ∀ t : List ℝ, t.Perm (ρ :: x₂ :: rest) → listCycleLength s.tour ≤ listCycleLength t := by
  have h' := h.withSecond
  have hρ : s.first = ρ := (Option.some.inj h'.head).symm
  have hinc (hz : ρ < x₂) : s.tour.Pairwise (· < ·) :=
    State.tour_pairwise h'.ordered fun p hp q hq hpq =>
      (h'.before_iff_of_lt (hρ ▸ hz) hp hq).mp hpq
  have hdec (hz : x₂ < ρ) : s.tour.Pairwise (· > ·) :=
    State.tour_pairwise h'.ordered fun p hp q hq hpq =>
      (h'.before_iff_of_gt (hρ ▸ hz) hp hq).mp hpq
  refine ⟨hinc, hdec, fun t ht => ?_⟩
  have hmem : ∀ x ∈ s.tour, x ∈ t := fun x hx => ht.mem_iff.mpr (h'.perm.mem_iff.mp hx)
  have hne : x₂ ≠ ρ := fun he => by
    have hnd := h'.nodup
    simp [he] at hnd
  rcases lt_or_gt_of_ne hne with hz | hz
  · exact listCycleLength_le_of_sorted_ge ((hdec hz).imp le_of_lt) hmem
  · exact listCycleLength_le_of_sorted ((hinc hz).imp le_of_lt) hmem

end Modified

end DeterministicInsertion
