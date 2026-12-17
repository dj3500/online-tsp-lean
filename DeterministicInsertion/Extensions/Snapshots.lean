module

public import DeterministicInsertion.Extensions.BatchInput

/-! Snapshots of the actual insertion guide, not arbitrary supplied hierarchies. -/

@[expose] public section

open Set Finset
open scoped Classical

namespace DeterministicInsertion.Extension

variable {α : Type*} [MetricSpace α] [DecidableEq α]

/-- `L_t`: the length of the tour of the guide after the arrivals `xs`. -/
noncomputable def guideLength (xs : List α) : ℝ := listCycleLength (onlineTour xs)

omit [DecidableEq α] in
/-- A closed tour through two points is at least twice as long as their distance. -/
theorem two_mul_dist_le_listCycleLength {x y : α} {l : List α} (hx : x ∈ l) (hy : y ∈ l) :
    2 * dist x y ≤ listCycleLength l := by
  have hpair (a b : α) : listCycleLength [a, b] = 2 * dist a b := by
    simp only [listCycleLength, List.cons_append, List.nil_append, pathFrom, add_zero, dist_comm b a]
    ring
  obtain ⟨s, t, rfl⟩ := List.append_of_mem hx
  rcases List.mem_append.mp hy with hy | hy
  · have hsub : [y, x].Sublist (s ++ x :: t) :=
      (List.singleton_sublist.mpr hy).append (List.singleton_sublist.mpr List.mem_cons_self)
    have h := listCycleLength_sublist hsub
    rwa [hpair, dist_comm] at h
  · rcases List.mem_cons.mp hy with rfl | hy
    · rw [dist_self, mul_zero]
      exact listCycleLength_sublist (List.nil_sublist _)
    · have hsub : [x, y].Sublist (s ++ x :: t) :=
        ((List.singleton_sublist.mpr hy).cons_cons x).trans (List.sublist_append_right s _)
      have h := listCycleLength_sublist hsub
      rwa [hpair] at h

structure Snapshot (xs : List α) where
  state : State α
  distinct : List α
  runs : RunsWithCopies xs distinct state

noncomputable def snapshot (xs : List α) (h : xs ≠ []) : Snapshot xs :=
  let w := Classical.indefiniteDescription _ (RunsWithCopies.exists h)
  let s := Classical.indefiniteDescription _ w.2
  ⟨s.1,w.1,s.2⟩

namespace Snapshot

variable {xs : List α} (P : Snapshot xs)

omit [DecidableEq α] in
theorem core : onlineCore xs = some P.state := P.runs.core

omit [DecidableEq α] in
theorem points {x : α} : x ∈ P.state.tour ↔ x ∈ xs :=
  P.runs.distinct.perm.mem_iff.trans (P.runs.mem_support x)

noncomputable def tree : LevelTree P.state.Node α := P.runs.distinct.identityTree

noncomputable def site (x : {x : α // x ∈ xs}) : P.state.Node :=
  let h := Classical.indefiniteDescription (fun p : Entry α => p ∈ P.state.entries ∧ p.point = x.1)
    (List.mem_map.mp (P.points.mpr x.2))
  ⟨h.1,State.mem_records.mpr h.2.1⟩

omit [DecidableEq α] in
theorem site_point (x : {x : α // x ∈ xs}) : P.tree.point (P.site x) = x.1 :=
  (Classical.indefiniteDescription (fun p : Entry α => p ∈ P.state.entries ∧ p.point = x.1)
    (List.mem_map.mp (P.points.mpr x.2))).2.2

noncomputable def guideNodes : List P.state.Node :=
  P.state.entries.attach.map fun p => ⟨p.1,State.mem_records.mpr p.2⟩

omit [DecidableEq α] in
theorem guideNodes_points : P.guideNodes.map P.tree.point = P.state.tour := by
  unfold guideNodes State.tour
  rw [List.map_map]
  change P.state.entries.attach.map (fun p => p.val.point) = _
  exact List.attach_map_val

omit [DecidableEq α] in
theorem guideNodes_all (x : P.state.Node) : x ∈ P.guideNodes :=
  List.mem_map.mpr ⟨⟨x.1,State.mem_records.mp x.2⟩,List.mem_attach _ _,rfl⟩

omit [DecidableEq α] in
theorem guideNodes_nodup : P.guideNodes.Nodup := by
  have h := (P.runs.distinct.perm.nodup_iff).mpr P.runs.distinct.nodup
  rw [← P.guideNodes_points] at h
  exact h.of_map _

omit [DecidableEq α] in
theorem guideNodes_ordered : P.guideNodes.Pairwise (fun a b => P.tree.key a ≤ P.tree.key b) := by
  have h := P.runs.distinct.ordered.imp (S := fun a b => a.key ≤ b.key) fun h => h.le
  change P.state.entries.Pairwise (fun a b => a.key ≤ b.key) at h
  refine List.pairwise_iff_getElem.mpr fun i j hi hj hij => ?_
  have hi' : i < P.state.entries.length := by simpa [guideNodes] using hi
  have hj' : j < P.state.entries.length := by simpa [guideNodes] using hj
  have hk := List.pairwise_iff_getElem.mp h i j hi' hj' hij
  simp only [guideNodes,List.getElem_map,List.getElem_attach]
  exact hk

/-- Repeated requests do not change the length of the guide: `L_t` is the length of the tour
through the distinct locations. -/
theorem tour_length : listCycleLength P.state.tour = guideLength xs := by
  rw [guideLength, P.runs.tour, listCycleLength_expand xs P.state.tour (fun _ hx => P.points.mp hx)]

theorem guide_length : listCycleLength (P.guideNodes.map P.tree.point) = guideLength xs := by
  rw [P.guideNodes_points, P.tour_length]

/-- Any two sites of the guide are at distance at most `L/2`. -/
theorem diameter (p q : P.state.Node) :
    dist (P.tree.point p) (P.tree.point q) ≤ guideLength xs / 2 := by
  have h := two_mul_dist_le_listCycleLength (List.mem_map_of_mem (f := P.tree.point) (P.guideNodes_all p))
    (List.mem_map_of_mem (f := P.tree.point) (P.guideNodes_all q))
  rw [P.guide_length] at h
  linarith

theorem only_root_high {j : ℤ} (h : guideLength xs < scale (j+1)) :
    ∀ p, P.tree.At j p → p = P.tree.root := by
  intro p hp
  by_contra hn
  have hb := hp.resolve_left hn
  have hd := P.diameter (P.tree.parent p) p
  have hl := (P.tree.edge p hn).2.2.1
  rw [scale_succ] at h
  linarith [scale_pos j, scale_strictMono.monotone hb]

end Snapshot

omit [DecidableEq α] in
theorem onlineCore_extends {xs ys : List α} (h : xs <+: ys) {s t : State α}
    (hs : onlineCore xs = some s) (ht : onlineCore ys = some t) : s.Extends t := by
  obtain ⟨r,rfl⟩ := h
  rw [onlineCore,List.foldl_append] at ht
  change List.foldl onlineStep (onlineCore xs) r = _ at ht
  rw [hs] at ht
  clear hs
  induction r generalizing s with
  | nil =>
    have he := Option.some.inj ht
    subst t
    exact State.Extends.refl _
  | cons x r ih =>
    change List.foldl onlineStep (onlineStep (some s) x) r = _ at ht
    by_cases h : s.Fresh x
    · rw [onlineStep,dite_eq_left h] at ht
      exact (s.insert_extends x h).trans (ih ht)
    · rw [onlineStep,dite_eq_right h] at ht
      exact ih ht

omit [DecidableEq α] in
theorem Snapshot.prefixHom {xs ys : List α} (P : Snapshot xs) (Q : Snapshot ys) (h : xs <+: ys) :
    P.tree.Hom Q.tree (onlineCore_extends h P.core Q.core).node :=
  P.runs.distinct.identityTree_extends Q.runs.distinct _

omit [DecidableEq α] in
theorem Snapshot.site_extends {xs ys : List α} (P : Snapshot xs) (Q : Snapshot ys) (h : xs <+: ys)
    (x : {x : α // x ∈ xs}) :
    (onlineCore_extends h P.core Q.core).node (P.site x) = Q.site ⟨x.1,h.sublist.subset x.2⟩ := by
  apply Q.tree.point_inj
  rw [Q.site_point]
  exact P.site_point x

theorem onlineGuideLength_mono {l r : List α} (h : l <+: r) :
    listCycleLength (onlineTour l) ≤ listCycleLength (onlineTour r) := by
  obtain ⟨s,rfl⟩ := h
  induction s using List.reverseRecOn with
  | nil => simp
  | append_singleton ys a ih =>
    rw [← List.append_assoc]
    obtain ⟨u,v,he,he'⟩ := onlineTour_legal (l ++ ys) a
    refine ih.trans (listCycleLength_sublist ?_)
    rw [he,he']
    exact (List.Sublist.cons _ (List.Sublist.refl _)).append_left _

end DeterministicInsertion.Extension
