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
    (hb₀ : scale j ≤ guideLength xs) (hb₁ : guideLength xs < scale (j+1))
    {a : CopyId P.state.Node × ℕ} (ha : a ∈ P.batchPlacements g N j batch) :
    a.2 < rootCopyBound g * branchCount g ^ batchDepth g N := by
  let d := batchDepth g N
  let base := j - (g : ℤ) * d
  let T := P.tree
  have hcell := (groupedRouting T base g).positions_cell (arrivalCopies T base (batch.map P.site))
    d T.root ha
  have he : bandLevel base g d = j := by simp [base,bandLevel]
  have hd := (batchDepth_spec hg hN).1
  refine grouped_batch_cells T base g (arrivalCopies T base (batch.map P.site)) d N hd hg
    (arrivalCopies_nodup ..) (by simpa [arrivalCopies_length] using hb)
    (fun _ hx => arrivalCopies_at T base _ hx) (fun p hp => P.only_root_high hb₁ p (he ▸ hp))
    P.guideNodes P.guideNodes_nodup P.guideNodes_all P.guideNodes_ordered P.guide_length.le
    (by rwa [he]) (by rwa [he, ← scale_succ]) (by rw [he]; exact guided_batch_bottom hg hN j) hcell

/-- The labels at a batch's occupied cells, in increasing cell order. -/
noncomputable def batchRead (g N : ℕ) (j : ℤ) (batch : List P.Request) : List α :=
  (P.batchPlacements g N j batch).filterMap fun a => (batch[a.1.serial]?).map Subtype.val

theorem batchRead_perm (g N : ℕ) (j : ℤ) (batch : List P.Request)
    (hne : batch ≠ []) (hband : guideLength xs < scale (j+1)) :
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

/-- Proposition prop:batch (One batch), part (b), for a batch of the actual guide. -/
theorem batchRead_bound {g N : ℕ} (hg : 0 < g) (hN : 0 < N) (j : ℤ)
    (batch : List P.Request) (hne : batch ≠ []) (hb : batch.length ≤ N)
    (hband₀ : scale j ≤ guideLength xs) (hband₁ : guideLength xs < scale (j+1))
    {incoming : ℝ} (hinc : incoming ≤ guideLength xs / 2) :
    incoming + linearLength (P.batchRead g N j batch) ≤ batchConstant g * guideLength xs := by
  let d := batchDepth g N
  let base := j - (g : ℤ) * d
  let T := P.tree
  let l := arrivalCopies T base (batch.map P.site)
  let C := groupedRouting T base g
  let read := C.positions l d T.root
  have he : bandLevel base g d = j := by simp [base,bandLevel]
  have hd := (batchDepth_spec hg hN).1
  have hTop (p : P.state.Node) (hp : T.At (bandLevel base g d) p) : p = T.root :=
    P.only_root_high hband₁ p (he ▸ hp)
  have hl : l ≠ [] := by
    intro h
    have h' := arrivalCopies_length T base (batch.map P.site)
    change l.length = _ at h'
    rw [h,List.length_nil,List.length_map] at h'
    exact hne (List.eq_nil_of_length_eq_zero h'.symm)
  have hroot := grouped_top T base g (h := d) hl (fun _ hx => arrivalCopies_at T base _ hx) hTop
  have hperm := C.positions_perm l d T.root hroot (arrivalCopies_nodup ..)
    (grouped_overflow_pos T base g) (grouped_bin_bound T base g)
  let actual (q : CopyId P.state.Node) := ((batch[q.serial]?).map Subtype.val).getD P.state.first
  have horigin (q : CopyId P.state.Node) (hq : q ∈ l) :
      ∃ (x : P.Request), batch[q.serial]? = some x ∧ q.node = bottomRepresentative T base (P.site x) := by
    obtain ⟨p,hp,hn⟩ := arrivalCopies_origin T base (batch.map P.site) hq
    rw [List.getElem?_map] at hp
    cases he : batch[q.serial]? with
    | none => simp [he] at hp
    | some x =>
      have h := Option.some.inj (show some (P.site x) = some p by simpa [he] using hp)
      exact ⟨x,rfl,h.symm ▸ hn⟩
  have hread : P.batchRead g N j batch = read.map (fun q => actual q.1) := by
    rw [batchRead,← List.filterMap_eq_map']
    apply List.filterMap_congr
    intro a ha
    obtain ⟨x,he,_⟩ := horigin a.1 (hperm.mem_iff.mp (List.mem_map_of_mem ha))
    simp [actual,he]
  have hclose (q : CopyId P.state.Node) (hq : q ∈ l) :
      dist (actual q) (T.point q.node) ≤ 3 * scale base := by
    obtain ⟨x,he,hq'⟩ := horigin q hq
    have h : actual q = T.point (P.site x) := by rw [P.site_point]; simp [actual,he]
    rw [h,hq']
    exact bottomRepresentative_close T base _
  have hc := grouped_batch_path_cost T base g d N hg hd l hl (arrivalCopies_nodup ..)
    (by simpa [l,arrivalCopies_length] using hb) (fun _ ha => arrivalCopies_at T base _ ha)
    hTop P.guideNodes P.guideNodes_nodup P.guideNodes_all P.guideNodes_ordered P.guide_length.le
    (by rwa [he]) (by rwa [he,← scale_succ]) (by rw [he]; exact guided_batch_bottom hg hN j)
    actual hclose hinc
  rwa [hread]

/-- An existing batch cell keeps its number after the guide and the batch grow. -/
theorem batchPlacements_extend {ys : List α} (Q : Snapshot ys) (h : xs <+: ys)
    (g N : ℕ) (j : ℤ) {batch : List P.Request} {more : List Q.Request}
    (hb : batch.map (fun x => (⟨x.1,h.sublist.subset x.2⟩ : Q.Request)) <+: more)
    (hb₁ : guideLength ys < scale (j+1))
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
