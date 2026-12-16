module

public import DeterministicInsertion.Extensions.BatchInput

/-! Snapshots of the actual insertion guide, not arbitrary supplied hierarchies. -/

@[expose] public section

open Set Finset
open scoped Classical

namespace DeterministicInsertion.Extension

variable {α : Type*} [MetricSpace α] [DecidableEq α]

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

noncomputable def sites : Finset α := P.state.tour.toFinset

noncomputable def offline : OfflineTour P.sites where
  first := P.state.tour.headD P.state.first
  rest := P.state.tour.tail
  vertices := by
    intro x
    have hne : P.state.tour ≠ [] := by
      intro he
      have h : P.state.first ∈ P.state.tour :=
        List.mem_map.mpr ⟨Entry.root P.state.first,P.state.root_mem,rfl⟩
      exact List.not_mem_nil (he ▸ h)
    have he : P.state.tour.headD P.state.first :: P.state.tour.tail = P.state.tour := by
      cases ht : P.state.tour with
      | nil => exact (hne ht).elim
      | cons a r => rfl
    rw [he]
    exact List.mem_toFinset.symm

theorem offline_length : P.offline.length = listCycleLength (onlineTour xs) := by
  rw [P.runs.tour,listCycleLength_expand xs P.state.tour (fun _ hx => P.points.mp hx)]
  have hne : P.state.tour ≠ [] := by
    have hm : P.state.first ∈ P.state.tour := List.mem_map.mpr ⟨_,P.state.root_mem,rfl⟩
    exact fun h => List.not_mem_nil (h ▸ hm)
  change pathFrom (P.state.tour.headD P.state.first)
    (P.state.tour.tail ++ [P.state.tour.headD P.state.first]) = listCycleLength P.state.tour
  cases he : P.state.tour with
  | nil => exact (hne he).elim
  | cons p l => rfl

theorem vertex_mem (p : P.state.Node) : P.tree.point p ∈ P.sites :=
  List.mem_toFinset.mpr (List.mem_map.mpr ⟨p.1,State.mem_records.mp p.2,rfl⟩)

noncomputable def embeddedTree : LevelTree P.state.Node (P.sites → ℝ) :=
  P.runs.distinct.levelTree (fun p => distanceVertex P.sites (P.tree.point p))
    (fun p _ => distanceVertex_eq _ (P.vertex_mem p))

theorem viewHom : P.tree.Hom P.embeddedTree id :=
  P.runs.distinct.levelTree_view _ (fun p _ => distanceVertex_eq _ (P.vertex_mem p))

theorem diameter (p q : P.state.Node) :
    dist (P.tree.point p) (P.tree.point q) ≤ P.offline.length / 2 := by
  have hp := P.offline.sites_in_walk (P.offline.mem_sites.mpr ⟨_,P.vertex_mem p,rfl⟩)
  have hq := P.offline.sites_in_walk (P.offline.mem_sites.mpr ⟨_,P.vertex_mem q,rfl⟩)
  have he := closed_walk_diameter P.offline.closed P.offline.frame.speed hp hq
  rwa [distanceVertex_eq _ (P.vertex_mem p)] at he

theorem only_root_high {j : ℤ} (h : P.offline.length < scale (j+1)) :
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
