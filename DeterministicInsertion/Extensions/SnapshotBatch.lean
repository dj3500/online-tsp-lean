module

public import DeterministicInsertion.Extensions.Snapshots

/-! One batch on a prefix of the actual online guide. -/

@[expose] public section

open Set Finset
open scoped BigOperators Classical

namespace DeterministicInsertion.Extension

variable {α : Type*} [MetricSpace α] [DecidableEq α]

namespace Snapshot

variable {xs : List α} (P : Snapshot xs)

abbrev Request (_P : Snapshot xs) := {x : α // x ∈ xs}

noncomputable local instance (s : State α) : DecidableEq s.Node := Classical.decEq _

noncomputable def batchPlacements (g N : ℕ) (j : ℤ) (batch : List P.Request) :
    List (CopyId P.state.Node × ℕ) :=
  let d := batchDepth g N
  let base := j - (g : ℤ) * d
  (groupedRouting P.tree base g).positions (arrivalCopies P.tree base (batch.map P.site)) d P.tree.root

omit [DecidableEq α] in
theorem batchPlacements_sorted (g N : ℕ) (j : ℤ) (batch : List P.Request) :
    (P.batchPlacements g N j batch).Pairwise fun a b => a.2 < b.2 := by
  have hQ : 0 < overflowCount g := by
    have h := Nat.le_ceil ((2 : ℝ) * scale g)
    have h' : (0 : ℝ) < overflowCount g := by
      change 0 < (⌈(2 : ℝ) * scale g⌉₊ : ℝ)
      linarith [scale_pos (g : ℤ)]
    exact_mod_cast h'
  exact Routing.positions_ordered _ _ _ _ (arrivalCopies_nodup ..) hQ
    (fun i w => grouped_bin_bound P.tree _ g i w)

theorem batchPlacements_bound {g N : ℕ} (hg : 0 < g) (hN : 0 < N) (j : ℤ) (batch : List P.Request)
    (hb : batch.length ≤ N)
    (hb₀ : scale j ≤ P.offline.length) (hb₁ : P.offline.length < scale (j+1))
    {a : CopyId P.state.Node × ℕ} (ha : a ∈ P.batchPlacements g N j batch) :
    a.2 < rootCopyBound g * branchCount g ^ batchDepth g N := by
  let d := batchDepth g N
  let base := j - (g : ℤ) * d
  let C := groupedRouting P.tree base g
  let l := arrivalCopies P.tree base (batch.map P.site)
  let T := P.embeddedTree
  let F := P.offline.frame
  let H := P.viewHom
  have hview : C.Hom (groupedRouting T base g) id := H.grouped base g
  have hcell := C.positions_cell l d P.tree.root ha
  have hcell' := List.mem_map_of_mem (f := Routing.mapCell id) hcell
  rw [← hview.cells_map] at hcell'
  have hmap : l.map (CopyId.map id) = arrivalCopies T base (batch.map P.site) := by
    rw [← arrivalCopies_map H, List.map_id]
  rw [hmap] at hcell'
  have he : bandLevel base g d = j := by simp [base,bandLevel]
  have hd := (batchDepth_spec hg hN).1
  obtain ⟨Z,hnet,hZ⟩ := P.offline.exceptional_nets
  refine grouped_batch_cells T base g F (arrivalCopies T base (batch.map P.site)) d N hd hg
    (arrivalCopies_nodup ..) (by simpa [arrivalCopies_length] using hb) (fun _ hx => arrivalCopies_at T base _ hx)
    (fun p hp => ?_) (fun p => ?_) (fun p hp => ?_) (fun i hi => ?_) ?_ ?_ ?_ Z (fun i _ => hnet i)
    (hZ _ (fun i hi => ?_)) hcell'
  · rw [he] at hp
    exact P.only_root_high hb₁ p hp
  · exact P.offline.mem_sites.mpr ⟨_,P.vertex_mem p,rfl⟩
  · rw [he]
    have ht := P.only_root_high hb₁ p
    by_contra! h
    exact hp (ht (Or.inr h.le))
  · exact (scale_strictMono.monotone ((mem_Icc.mp hi).2.trans_eq he)).trans hb₀
  · rwa [he]
  · rw [he, ← scale_succ]
    exact hb₁
  · rw [he]
    exact guided_batch_bottom hg hN j
  · exact (scale_strictMono.monotone ((mem_Icc.mp hi).2.trans_eq he)).trans hb₀

/-- The labels at a batch's occupied cells, in increasing cell order. -/
noncomputable def batchRead (g N : ℕ) (j : ℤ) (batch : List P.Request) : List α :=
  (P.batchPlacements g N j batch).filterMap fun a => (batch[a.1.serial]?).map Subtype.val

theorem batchRead_perm (g N : ℕ) (j : ℤ) (batch : List P.Request)
    (hne : batch ≠ []) (hband : P.offline.length < scale (j+1)) :
    (P.batchRead g N j batch).Perm (batch.map Subtype.val) := by
  let d := batchDepth g N
  let base := j - (g : ℤ) * d
  let C := groupedRouting P.tree base g
  let l := arrivalCopies P.tree base (batch.map P.site)
  have hl : l ≠ [] := by
    intro he
    have h := arrivalCopies_length P.tree base (batch.map P.site)
    change l.length = _ at h
    rw [he,List.length_nil,List.length_map] at h
    exact hne (List.eq_nil_of_length_eq_zero h.symm)
  have hroot : C.active l d = {P.tree.root} :=
    grouped_top P.tree base g (h := d) hl (fun _ hx => arrivalCopies_at P.tree base _ hx)
      (fun p hp => P.only_root_high hband p (by simpa [bandLevel,base] using hp))
  have hp := C.positions_perm l d P.tree.root hroot (arrivalCopies_nodup ..)
    (grouped_overflow_pos P.tree base g) (grouped_bin_bound P.tree base g)
  have hperm := hp.filterMap (fun c => (batch[c.serial]?).map Subtype.val)
  rw [List.filterMap_map] at hperm
  change (P.batchRead g N j batch).Perm (l.filterMap _ ) at hperm
  refine hperm.trans (List.Perm.of_eq ?_)
  dsimp only [l]
  rw [arrivalCopies,List.zipIdx_map,List.filterMap_map,List.filterMap_map]
  have he : (batch.zipIdx 0).filterMap
      (fun a => (batch[a.2]?).map Subtype.val) = (batch.zipIdx 0).map (fun a => a.1.val) := by
    rw [← List.filterMap_eq_map']
    apply List.filterMap_congr
    intro a ha
    obtain ⟨_,hidx,hx⟩ := List.mem_zipIdx (x := a.1) (i := a.2) (by cases a; exact ha)
    simp only [zero_add,Nat.sub_zero] at hidx hx
    rw [List.getElem?_eq_getElem hidx, ← hx]
    rfl
  change (batch.zipIdx 0).filterMap (fun a => (batch[a.2]?).map Subtype.val) = _
  rw [he, ← show Subtype.val ∘ Prod.fst = (fun a : P.Request × ℕ => a.1.val) from rfl,
    ← List.map_map,List.zipIdx_map_fst]

private theorem actual_guide_cost : listCycleLength (P.guideNodes.map P.embeddedTree.point) ≤
    P.offline.frame.length := by
  have h : P.guideNodes.map P.embeddedTree.point = P.state.tour.map (distanceVertex P.sites) := by
    rw [← P.guideNodes_points,List.map_map]
    rfl
  rw [h,listCycleLength_map_isometricOn (distanceVertex P.sites) P.state.tour
    (fun a ha _ _ => distanceVertex_eq P.sites (List.mem_toFinset.mpr ha))]
  change listCycleLength P.state.tour ≤ P.offline.length
  rw [P.offline_length, P.runs.tour,
    listCycleLength_expand xs P.state.tour (fun _ hx => P.points.mp hx)]

theorem batchRead_bound {g N : ℕ} (hg : 0 < g) (hN : 0 < N) (j : ℤ)
    (batch : List P.Request) (hne : batch ≠ []) (hb : batch.length ≤ N)
    (hband₀ : scale j ≤ P.offline.length) (hband₁ : P.offline.length < scale (j+1))
    {incoming : ℝ} (hinc : incoming ≤ P.offline.length / 2) :
    incoming + linearLength (P.batchRead g N j batch) ≤ batchConstant g * P.offline.length := by
  let d := batchDepth g N
  let base := j - (g : ℤ) * d
  let T := P.embeddedTree
  let F := P.offline.frame
  let l := arrivalCopies T base (batch.map P.site)
  let C := groupedRouting T base g
  let read := C.positions l d T.root
  have he : bandLevel base g d = j := by simp [base,bandLevel]
  have hd := (batchDepth_spec hg hN).1
  have hTop (p : P.state.Node) (hp : T.At (bandLevel base g d) p) : p = T.root := by
    rw [he] at hp
    exact P.only_root_high hband₁ p ((P.viewHom.at_iff _ _).mp hp)
  have hbirth (p : P.state.Node) (hp : p ≠ T.root) : T.birth p ≤ bandLevel base g d := by
    by_contra! h
    exact hp (hTop p (Or.inr h.le))
  have hsite (p : P.state.Node) : T.point p ∈ F.sites :=
    P.offline.mem_sites.mpr ⟨_,P.vertex_mem p,rfl⟩
  have hl : l ≠ [] := by
    intro h
    have h' := arrivalCopies_length T base (batch.map P.site)
    change l.length = _ at h'
    rw [h,List.length_nil,List.length_map] at h'
    exact hne (List.eq_nil_of_length_eq_zero h'.symm)
  have hroot := grouped_top T base g (h := d) hl (fun _ hx => arrivalCopies_at T base _ hx) hTop
  have hperm := C.positions_perm l d T.root hroot (arrivalCopies_nodup ..)
    (grouped_overflow_pos T base g) (grouped_bin_bound T base g)
  have hread : P.batchPlacements g N j batch = read := by
    have hm := (P.viewHom.grouped base g).positions_map d P.tree.root
      (arrivalCopies P.tree base (batch.map P.site))
    rw [← arrivalCopies_map P.viewHom,List.map_id] at hm
    rw [show (Routing.mapPosition (id : P.state.Node → P.state.Node)) = id from by
      funext a
      obtain ⟨⟨v,n⟩,k⟩ := a
      rfl, List.map_id] at hm
    exact hm.symm
  let actual (q : CopyId P.state.Node) := ((batch[q.serial]?).map Subtype.val).getD P.state.first
  have horigin (q : CopyId P.state.Node) (hq : q ∈ l) :
      ∃ (x : P.Request), batch[q.serial]? = some x ∧
        q.node = bottomRepresentative T base (P.site x) ∧ actual q ∈ P.sites := by
    obtain ⟨p,hp,hn⟩ := arrivalCopies_origin T base (batch.map P.site) hq
    rw [List.getElem?_map] at hp
    cases he : batch[q.serial]? with
    | none => simp [he] at hp
    | some x =>
      have h := Option.some.inj (show some (P.site x) = some p by simpa [he] using hp)
      refine ⟨x,rfl,h.symm ▸ hn,?_⟩
      change ((batch[q.serial]?).map Subtype.val).getD P.state.first ∈ P.sites
      rw [he,Option.map_some,Option.getD_some]
      exact List.mem_toFinset.mpr (P.points.mpr x.2)
  have hphys {a : CopyId P.state.Node × ℕ} (ha : a ∈ read) : a.1 ∈ l :=
    hperm.mem_iff.mp (List.mem_map_of_mem ha)
  have hread' : P.batchRead g N j batch = read.map (fun q => actual q.1) := by
    rw [batchRead,hread,← List.filterMap_eq_map']
    apply List.filterMap_congr
    intro a ha
    obtain ⟨x,he,_,_⟩ := horigin a.1 (hphys ha)
    simp [actual,he]
  let req := fun q => distanceVertex P.sites (actual q)
  have hclose (q : CopyId P.state.Node) (hq : q ∈ l) :
      dist (req q) (T.point q.node) ≤ 3 * scale base := by
    obtain ⟨x,he,hq',hS⟩ := horigin q hq
    have h : actual q = P.tree.point (P.site x) := by rw [P.site_point]; simp [actual,he]
    change dist (distanceVertex P.sites (actual q)) (distanceVertex P.sites (P.tree.point q.node)) ≤ _
    rw [distanceVertex_eq _ hS,h,hq']
    rw [show bottomRepresentative T base (P.site x) = bottomRepresentative P.tree base (P.site x) by
      change T.ancestor (min (P.tree.birth (P.site x)) base) base (P.site x) = _
      exact P.viewHom.ancestor ..]
    exact bottomRepresentative_close P.tree base _
  obtain ⟨Z,hnet,hZ⟩ := P.offline.exceptional_nets
  have hsc (i : ℤ) (hi : i ∈ Finset.Icc base (bandLevel base g d)) : scale i ≤ F.length :=
    (scale_strictMono.monotone ((mem_Icc.mp hi).2.trans_eq he)).trans hband₀
  have hc := grouped_batch_path_cost F T base g d N hg hd l hl (arrivalCopies_nodup ..)
    (by simpa [l,arrivalCopies_length] using hb) (fun _ ha => arrivalCopies_at T base _ ha)
    hTop hbirth hsite hsc (by rwa [he]) (by rwa [he,← scale_succ]) (by rw [he]; exact guided_batch_bottom hg hN j)
    Z (fun i _ => hnet i) (hZ _ hsc) P.guideNodes P.guideNodes_nodup P.guideNodes_all P.guideNodes_ordered
    P.actual_guide_cost req hclose hinc
  have hlen : linearLength (read.map (fun a => req a.1)) = linearLength (P.batchRead g N j batch) := by
    rw [hread']
    change linearLength (read.map ((distanceVertex P.sites) ∘ fun q => actual q.1)) = _
    rw [← List.map_map]
    apply linearLength_map_isometricOn
    intro a ha b hb
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ha
    obtain ⟨_,_,_,hS⟩ := horigin q.1 (hphys hq)
    exact distanceVertex_eq _ hS
  change incoming + linearLength (read.map (fun a => req a.1)) ≤ _ at hc
  rwa [hlen] at hc

/-- An existing batch cell keeps its number after the guide and the batch grow. -/
theorem batchPlacements_extend {ys : List α} (Q : Snapshot ys) (h : xs <+: ys)
    (g N : ℕ) (j : ℤ) {batch : List P.Request} {more : List Q.Request}
    (hb : batch.map (fun x => (⟨x.1,h.sublist.subset x.2⟩ : Q.Request)) <+: more)
    (hb₁ : Q.offline.length < scale (j+1))
    {a : CopyId P.state.Node × ℕ} (ha : a ∈ P.batchPlacements g N j batch) :
    (a.1.map (onlineCore_extends h P.core Q.core).node,a.2) ∈ Q.batchPlacements g N j more := by
  let d := batchDepth g N
  let base := j - (g : ℤ) * d
  let f := (onlineCore_extends h P.core Q.core).node
  let C := groupedRouting P.tree base g
  let D := groupedRouting Q.tree base g
  let l := batch.map P.site
  let r := more.map Q.site
  let L := arrivalCopies P.tree base l
  let R := arrivalCopies Q.tree base r
  have hr : r ≠ [] := by
    intro he
    have h' := hb.length_le
    have hmore : more = [] := List.map_eq_nil_iff.mp he
    rw [hmore,List.length_nil,List.length_map,Nat.le_zero] at h'
    have hbatch := List.eq_nil_of_length_eq_zero h'
    have hmem := List.mem_map_of_mem (f := Prod.fst) (C.positions_cell L d P.tree.root ha)
    rw [C.cells_keys] at hmem
    change a.1 ∈ arrivalCopies P.tree base (batch.map P.site) at hmem
    simp [hbatch,arrivalCopies] at hmem
  have hmap : l.map f <+: r := by
    have he : l.map f =
        (batch.map (fun x => (⟨x.1,h.sublist.subset x.2⟩ : Q.Request))).map Q.site := by
      simp only [l,List.map_map]
      exact List.map_congr_left fun x _ => P.site_extends Q h x
    rw [he]
    exact hb.map Q.site
  have haddr := batchCells_extend (P.prefixHom Q h) base g d hmap
  have hm := List.mem_map_of_mem (f := Routing.mapCell f) (C.positions_cell L d P.tree.root ha)
  have hm' : (a.1.map f, some a.2) ∈ D.cells 0 d R := haddr.sublist.subset hm
  have hTop (p : Q.state.Node) (hp : Q.tree.At (bandLevel base g d) p) : p = Q.tree.root := by
    have he : bandLevel base g d = j := by simp [base,bandLevel]
    rw [he] at hp
    exact Q.only_root_high hb₁ p hp
  have hR : R ≠ [] := by
    intro he
    have h := arrivalCopies_length Q.tree base r
    rw [show arrivalCopies Q.tree base r = [] from he,List.length_nil] at h
    exact hr (List.eq_nil_of_length_eq_zero h.symm)
  have hroot := grouped_top Q.tree base g hR (fun _ hx => arrivalCopies_at Q.tree base _ hx) hTop
  have hkey : a.1.map f ∈ R := by
    rw [← D.cells_keys 0 d R]
    exact List.mem_map_of_mem hm'
  obtain ⟨n,hn⟩ := D.positions_hits R d Q.tree.root hroot hkey
  have hn' := D.positions_cell R d Q.tree.root hn
  have hN : ((D.cells 0 d R).map Prod.fst).Nodup := by rw [D.cells_keys]; exact arrivalCopies_nodup ..
  have hsame := (List.nodup_map_iff_inj_on hN.of_map).mp hN _ hm' _ hn' rfl
  have he : a.2 = n := Option.some.inj (congrArg Prod.snd hsame)
  rw [he]
  exact hn

end Snapshot

end DeterministicInsertion.Extension
