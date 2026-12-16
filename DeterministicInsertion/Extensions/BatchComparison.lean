module

public import DeterministicInsertion.Extensions.BatchRead
public import DeterministicInsertion.Extensions.GroupedRouting

/-! Pay for changing the guide order to the order of the routed copies. -/

@[expose] public section

open Finset
open scoped Classical

namespace DeterministicInsertion.Extension

namespace Routing

variable {V Y K : Type*} [DecidableEq V] [PseudoMetricSpace Y] [LinearOrder K]
variable (C : Routing V) (l : List (CopyId V))

noncomputable def guideRead (point : V → Y) (key : V → K) : ℕ → V → Piece Y
  | 0, u => C.nodeRead l point ⟨0,u⟩
  | i + 1, u => Piece.joinOr ⟨point u,[]⟩
      ((C.orderedChildren l key ⟨i + 1,u⟩).map (guideRead point key i))

omit [PseudoMetricSpace Y] in
theorem copyRead_origin (point : V → Y) (i : ℕ) {x : CopyId V}
    (hx : x ∈ C.layer 0 i l) {y : Y} (hy : y ∈ (C.copyRead l point i x).word) :
    ∃ a ∈ l, point a.node = y ∧ C.climb 0 i a.node = x.node := by
  induction i generalizing x y with
  | zero =>
    have he : y = point x.node := List.mem_singleton.mp hy
    exact ⟨x,hx,he.symm,rfl⟩
  | succ i ih =>
    rw [copyRead, Piece.word_joinOr (fun he =>
      C.assigned_nonempty l hx (List.map_eq_nil_iff.mp he))] at hy
    obtain ⟨P,hP,hyp⟩ := List.mem_flatMap.mp hy
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hP
    obtain ⟨ht',he⟩ := C.mem_assigned.mp ht
    have htL : t.child ∈ C.layer 0 i l := by
      rw [← C.tickets_children i [] (C.layer 0 i l)]
      exact List.mem_map_of_mem ht'
    obtain ⟨a,ha,hy,hr⟩ := ih htL hyp
    have he' := C.ticket_above_node i ht'
    exact ⟨a,ha,hy,by rw [climb_succ_last,zero_add,hr,← he',he]⟩

theorem children_nonempty {i : ℕ} {u : V} (hu : u ∈ C.active l (i+1)) (key : V → K) :
    C.orderedChildren l key ⟨i+1,u⟩ ≠ [] := by
  obtain ⟨a,ha,rfl⟩ := C.mem_active.mp hu
  obtain ⟨x,hx,he⟩ := C.parents_origin ha
  have hx' : x.node ∈ C.history l ⟨i+1,a.node⟩ :=
    C.mem_childHistory.mpr ⟨x,by simpa only [Nat.add_sub_cancel] using hx,rfl,
      by simpa only [Nat.add_sub_cancel,zero_add] using he.symm⟩
  exact fun h => List.not_mem_nil (h ▸ C.mem_orderedChildren.mpr hx')

theorem child_present {i : ℕ} {u x : V} {key : V → K}
    (hx : x ∈ C.orderedChildren l key ⟨i+1,u⟩) : x ∈ C.active l i := by
  have h := C.mem_orderedChildren.mp hx
  obtain ⟨a,ha,rfl,_⟩ := C.mem_childHistory.mp h
  exact C.mem_active.mpr ⟨a,by simpa only [Nat.add_sub_cancel] using ha,rfl⟩

omit [PseudoMetricSpace Y] in
theorem byChild_nodeRead (point : V → Y) (key : V → K) (hkey : Function.Injective key)
    {i : ℕ} {u : V} (hu : u ∈ C.active l (i+1)) (hn : l.Nodup) (hbin : ∀ i w, C.bin i w < C.preferred) :
    Piece.joinOr ⟨point u,[]⟩ ((C.byChild l key ⟨i+1,u⟩).map fun t => C.copyRead l point i t.child) =
      Piece.joinOr ⟨point u,[]⟩ ((C.orderedChildren l key ⟨i+1,u⟩).map fun x => C.nodeRead l point ⟨i,x⟩) := by
  let groups := C.orderedChildren l key ⟨i+1,u⟩
  have hg := C.children_nonempty l hu key
  have hgn (x : V) (hx : x ∈ groups) : C.copiesAt l i x ≠ [] := by
    obtain ⟨a,ha,rfl⟩ := C.mem_active.mp (C.child_present l hx)
    exact fun h => List.not_mem_nil (h ▸ C.mem_copiesAt.mpr ⟨ha,rfl⟩)
  have he := C.child_groups l key hkey (i := i) (u := u) hn hbin
  have hm : (C.byChild l key ⟨i+1,u⟩).map (fun t => C.copyRead l point i t.child) =
      groups.flatMap (fun x => (C.copiesAt l i x).map (C.copyRead l point i)) := by
    change (C.byChild l key ⟨i+1,u⟩).map (C.copyRead l point i ∘ Ticket.child) = _
    rw [← List.map_map, he, List.map_flatMap]
  have hne : groups.flatMap (fun x => (C.copiesAt l i x).map (C.copyRead l point i)) ≠ [] := by
    obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ hg
    obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil _ (hgn x hx)
    exact fun he => List.not_mem_nil (he ▸ List.mem_flatMap.mpr ⟨x,hx,List.mem_map_of_mem ha⟩)
  apply Piece.word_inj
  rw [hm, Piece.word_joinOr hne, Piece.word_joinOr (fun he => hg (List.map_eq_nil_iff.mp he)),
    List.flatMap_map, List.flatMap_assoc]
  apply List.flatMap_congr
  intro x hx
  rw [nodeRead, Piece.word_joinOr (fun he => hgn x hx (List.map_eq_nil_iff.mp he))]

/-- Local geometry enters through the diameter and the comparison of preferred
slots. The lists compared in the result are built from the routing trace. -/
theorem routed_batch_delta (point : V → Y) (key : V → K) (hkey : Function.Injective key)
    (h g : ℕ) (base : ℤ) (hh : 0 < h) (root : V)
    (hroot : C.active l h = {root}) (hn : l.Nodup)
    (hbin : ∀ i w, C.bin i w < C.preferred)
    (ordered : Node V → Prop)
    (hord : ∀ v ∈ C.internal l h, ordered v →
      ∀ a ∈ C.history l v, ∀ b ∈ C.history l v, key a < key b →
        C.bin (v.1 - 1) a < C.bin (v.1 - 1) b)
    (hdiam : ∀ v ∈ C.internal l h, ∀ a ∈ l, ∀ b ∈ l,
      C.climb 0 v.1 a.node = v.2 → C.climb 0 v.1 b.node = v.2 →
        dist (point a.node) (point b.node) ≤ 6 * scale (bandLevel base g v.1)) :
    let B := C.copyBudget l h g base hh root hroot ordered
    (C.nodeRead l point ⟨h,root⟩).length - (C.guideRead l point key h root).length ≤
      6 * (C.preferred + 2 : ℝ) * (B.disorderWeight + B.overflowWeight) := by
  let B := C.copyBudget l h g base hh root hroot ordered
  apply batch_representative_cost B C.preferred (fun v => C.guideRead l point key v.1 v.2) (C.nodeRead l point)
  · intro v hv
    have he := (C.mem_leaves.mp hv).1
    obtain ⟨i,u⟩ := v
    cases he
    rfl
  · intro v hv
    obtain ⟨i,u⟩ := v
    obtain ⟨hi,hih,hu⟩ := C.mem_internal.mp hv
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt hi)
    let v : Node V := ⟨i+1,u⟩
    let G := C.orderedChildren l key v
    let default : Piece Y := ⟨point u, []⟩
    let mid := Piece.joinOr default ((C.byChild l key v).map (fun t => C.copyRead l point i t.child))
    have hG := C.children_nonempty l hu key
    obtain ⟨a,r,hG'⟩ : ∃ a r, G = a :: r := by
      cases he : G with
      | nil => exact (hG he).elim
      | cons a r => exact ⟨a,r,rfl⟩
    let sub := r.map (fun x => (⟨i,x⟩ : Node V))
    have he : (a :: r).map (fun x => (⟨i,x⟩ : Node V)) = ⟨i,a⟩ :: sub := rfl
    have hnodup : (⟨i,a⟩ :: sub).Nodup := by
      have h := (sortOn_perm key (C.history l v).toFinset.toList).nodup_iff.mpr (Finset.nodup_toList _)
      change G.Nodup at h
      rw [hG'] at h
      rw [← he]
      exact (List.nodup_map_iff_inj_on h).mpr (fun x _ y _ he => congrArg (fun z : Node V => z.2) he)
    have hsub : (⟨i,a⟩ :: sub).toFinset = B.children v := by
      ext w
      rw [← he,List.mem_toFinset,List.mem_map]
      change _ ↔ w ∈ C.branch l v
      rw [branch,mem_sigma,mem_singleton,List.mem_toFinset]
      simp only [v,Nat.add_sub_cancel]
      constructor
      · rintro ⟨x,hx,rfl⟩
        exact ⟨rfl,C.mem_orderedChildren.mp (hG'.symm ▸ hx)⟩
      · rintro ⟨h₀,h₁⟩
        refine ⟨w.2, ?_, ?_⟩
        · rw [← hG']; exact C.mem_orderedChildren.mpr h₁
        · obtain ⟨n,x⟩ := w
          cases h₀
          rfl
    refine ⟨⟨i,a⟩, sub, mid, hnodup, hsub, ?_, ?_, ?_⟩
    · change Piece.joinOr default (G.map (C.guideRead l point key i)) = _
      rw [hG']
      simp [sub,List.map_map,Function.comp_def,Piece.joinOr]
    · unfold mid
      rw [C.byChild_nodeRead l point key hkey hu hn hbin]
      change Piece.joinOr default (G.map (fun x => C.nodeRead l point ⟨i,x⟩)) = _
      rw [hG']
      simp [sub,List.map_map,Function.comp_def,Piece.joinOr]
    · have hnot : C.atNode l v ≠ [] := by
        intro he
        have h := C.atNode_labels l v
        rw [he,List.map_nil] at h
        have h' : G = [] := by simp [G,orderedChildren,← h,sortOn]
        exact hG h'
      have hor : ordered v → ∀ a ∈ C.history l v, ∀ b ∈ C.history l v, key a < key b →
          C.bin i a < C.bin i b := by
        simpa only [v,Nat.add_sub_cancel] using hord v hv
      have hDiam : ∀ x ∈ mid.word, ∀ y ∈ mid.word,
          dist x y ≤ 6 * scale (bandLevel base g (i+1)) := by
        have horigin (x : Y) (hx : x ∈ mid.word) :
            ∃ a ∈ l, point a.node = x ∧ C.climb 0 (i + 1) a.node = u := by
          have hn' : C.byChild l key v ≠ [] := fun he => by
            have h : (C.atNode l v).Perm (C.byChild l key v) := (sortOn_perm ..).symm
            rw [he] at h
            exact hnot h.eq_nil
          unfold mid at hx
          rw [Piece.word_joinOr (fun he => hn' (List.map_eq_nil_iff.mp he))] at hx
          obtain ⟨P,hP,hx⟩ := List.mem_flatMap.mp hx
          obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hP
          have hP : (C.byChild l key v).Perm (C.atNode l v) := sortOn_perm ..
          have hA := hP.mem_iff.mp ht
          have hT := List.mem_filter.mp hA
          have hT' : t ∈ C.tickets i [] (C.layer 0 i l) := by
            simpa only [v,Nat.add_sub_cancel] using hT.1
          have htu : t.above.node = u := of_decide_eq_true hT.2
          have htc : t.child ∈ C.layer 0 i l := by
            rw [← C.tickets_children i [] (C.layer 0 i l)]
            exact List.mem_map_of_mem hT'
          obtain ⟨a,ha,hax,hc⟩ := C.copyRead_origin l point i htc hx
          have hcl := C.ticket_above_node i hT'
          exact ⟨a,ha,hax,by rw [climb_succ_last,zero_add,hc,← hcl,htu]⟩
        intro x hx y hy
        obtain ⟨a,ha,rfl,hax⟩ := horigin x hx
        obtain ⟨b,hb,rfl,hby⟩ := horigin y hy
        exact hdiam v hv a ha b hb hax hby
      have hd := C.routed_delta l key hkey v (fun t => C.copyRead l point i t.child) default
        (scale_pos (bandLevel base g (i+1))).le hbin hnot (ordered v)
        (by simpa only [v,Nat.add_sub_cancel] using hor) hDiam
      rw [← C.nodeRead_inSlots l point hn hbin hu] at hd
      refine hd.trans ?_
      change _ ≤ 6 * (C.preferred + 2 : ℝ) * scale (bandLevel base g (i+1)) *
        ((↑(if ordered v then 0 else (C.branch l v).card : ℕ) : ℝ) + C.excess l v)
      by_cases hw : ordered v
      · simp [hw]
      · simp only [hw, ite_false]
        have hc : (1 : ℝ) ≤ (C.branch l v).card := by
          change (⟨i,a⟩ :: sub).toFinset = C.branch l v at hsub
          have h : (C.branch l v).Nonempty := ⟨⟨i,a⟩, by rw [← hsub]; simp⟩
          exact_mod_cast Finset.card_pos.mpr h
        gcongr
        positivity [scale_pos (bandLevel base g (i+1))]

end Routing

end DeterministicInsertion.Extension
