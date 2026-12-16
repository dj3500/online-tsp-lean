module

public import DeterministicInsertion.Extensions.OrderedGroups

/-! Reading the occupied contents of a copy and of all copies of a node. -/

@[expose] public section

open Set
open scoped Classical

namespace DeterministicInsertion.Extension

namespace Routing

variable {V Y : Type*} [DecidableEq V] (C : Routing V) (l : List (CopyId V))

def copiesAt (i : ℕ) (u : V) : List (CopyId V) :=
  sortOn CopyId.serial ((C.layer 0 i l).filter (fun x => x.node = u))

theorem mem_copiesAt {l : List (CopyId V)} {i : ℕ} {u : V} {x : CopyId V} :
    x ∈ C.copiesAt l i u ↔ x ∈ C.layer 0 i l ∧ x.node = u := by
  unfold copiesAt
  rw [(sortOn_perm ..).mem_iff, List.mem_filter, decide_eq_true_eq]

def assigned (i : ℕ) (x : CopyId V) : List (Ticket V) :=
  sortOn Ticket.slot ((C.tickets i [] (C.layer 0 i l)).filter fun t => t.above = x)

theorem mem_assigned {l : List (CopyId V)} {i : ℕ} {x : CopyId V} {t : Ticket V} :
    t ∈ C.assigned l i x ↔ t ∈ C.tickets i [] (C.layer 0 i l) ∧ t.above = x := by
  unfold assigned
  rw [(sortOn_perm ..).mem_iff, List.mem_filter, decide_eq_true_eq]

theorem assigned_nonempty {i : ℕ} {x : CopyId V} (hx : x ∈ C.layer 0 (i + 1) l) :
    C.assigned l i x ≠ [] := by
  intro he
  rw [layer, zero_add] at hx
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ((firstCopies_mem ..).mp hx).1
  have h : t ∈ C.assigned l i t.above := C.mem_assigned.mpr ⟨ht,rfl⟩
  exact List.not_mem_nil (he ▸ h)

def copyRead (point : V → Y) : ℕ → CopyId V → Piece Y
  | 0, x => ⟨point x.node, []⟩
  | i + 1, x => Piece.joinOr ⟨point x.node, []⟩
      ((C.assigned l i x).map fun t => copyRead point i t.child)

def nodeRead (point : V → Y) (v : Node V) : Piece Y :=
  Piece.joinOr ⟨point v.2, []⟩ ((C.copiesAt l v.1 v.2).map (C.copyRead l point v.1))

theorem Piece.word_joinOr {d : Piece Y} {r : List (Piece Y)} (hr : r ≠ []) :
    (Piece.joinOr d r).word = r.flatMap Piece.word := by
  cases r with
  | nil => exact (hr rfl).elim
  | cons a r => exact Piece.word_join a r

theorem Piece.word_inj : Function.Injective (Piece.word : Piece Y → List Y) := by
  intro ⟨a,l⟩ ⟨b,r⟩ h
  obtain ⟨rfl,rfl⟩ := List.cons.inj h
  rfl

theorem atNode_nodup (v : Node V) (hbin : ∀ i w, C.bin i w < C.preferred) :
    (C.atNode l v).Nodup := by
  apply List.Nodup.filter
  exact (C.tickets_pairwise _ _ _ (fun x _ => hbin ..)).imp
    (fun h he => h (congrArg (fun (t : Ticket V) => (t.above,t.slot)) he))

theorem copySerial_strict {i : ℕ} {u : V} (hn : l.Nodup) :
    (C.copiesAt l i u).Pairwise fun a b => a.serial < b.serial := by
  have hp := sortOn_perm CopyId.serial ((C.layer 0 i l).filter (fun x => x.node = u))
  have hn' := hp.nodup_iff.mpr ((C.layer_nodup 0 i hn).filter _)
  have h := sortOn_ordered CopyId.serial ((C.layer 0 i l).filter (fun x => x.node = u))
  refine (h.and hn').imp_of_mem ?_
  intro a b ha hb h
  have ha' := (C.mem_copiesAt.mp ha).2
  have hb' := (C.mem_copiesAt.mp hb).2
  exact lt_of_le_of_ne h.1 (fun he => h.2 (CopyId.same (ha'.trans hb'.symm) he))

theorem inSlots_groups {i : ℕ} {u : V} (hn : l.Nodup) (hbin : ∀ i w, C.bin i w < C.preferred) :
    C.inSlots l ⟨i + 1,u⟩ =
      (C.copiesAt l (i + 1) u).flatMap (C.assigned l i) := by
  let A := C.atNode l ⟨i + 1,u⟩
  have hp := group_sort Ticket.above CopyId.serial Ticket.slot A (C.copiesAt l (i + 1) u)
    (C.atNode_nodup l _ hbin) (C.copySerial_strict l hn) (by
      intro t ht
      have hh := List.mem_filter.mp ht
      have ht' : t ∈ C.tickets i [] (C.layer 0 i l) := by
        simpa only [Nat.add_sub_cancel] using hh.1
      exact C.mem_copiesAt.mpr ⟨by simpa only [layer, zero_add] using C.above_mem_parents ht',
        of_decide_eq_true hh.2⟩) (C.atNode_position_inj l _ hbin)
  unfold inSlots
  change sortOn (fun a => toLex (a.above.serial,a.slot)) A = _
  rw [hp]
  apply List.flatMap_congr
  intro x hx
  unfold assigned
  congr 1
  have hxu := (C.mem_copiesAt.mp hx).2
  dsimp only [A, atNode, Nat.add_sub_cancel]
  rw [List.filter_filter]
  refine List.filter_congr ?_
  intro t _
  by_cases h : t.above = x <;> simp [h,hxu]

theorem nodeRead_inSlots (point : V → Y) {i : ℕ} {u : V}
    (hn : l.Nodup) (hbin : ∀ i w, C.bin i w < C.preferred) (hu : u ∈ C.active l (i + 1)) :
    C.nodeRead l point ⟨i + 1,u⟩ =
      Piece.joinOr ⟨point u,[]⟩ ((C.inSlots l ⟨i + 1,u⟩).map fun t => C.copyRead l point i t.child) := by
  let s := C.copiesAt l (i + 1) u
  have hs : s ≠ [] := by
    obtain ⟨x,hx,he⟩ := C.mem_active.mp hu
    have hm : x ∈ s := C.mem_copiesAt.mpr ⟨hx,he⟩
    exact fun h => List.not_mem_nil (h ▸ hm)
  have hL : C.inSlots l ⟨i + 1,u⟩ ≠ [] := by
    rw [C.inSlots_groups l hn hbin]
    obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil s hs
    obtain ⟨t,ht⟩ := List.exists_mem_of_ne_nil _ (C.assigned_nonempty l (C.mem_copiesAt.mp hx).1)
    exact fun he => List.not_mem_nil (he ▸ List.mem_flatMap.mpr ⟨x,hx,ht⟩)
  apply Piece.word_inj
  unfold nodeRead
  rw [Piece.word_joinOr (fun he => hs (List.map_eq_nil_iff.mp he)),
    Piece.word_joinOr (fun he => hL (List.map_eq_nil_iff.mp he))]
  rw [C.inSlots_groups l hn hbin, List.map_flatMap, List.flatMap_assoc]
  simp only [List.flatMap_map]
  apply List.flatMap_congr
  intro x hx
  rw [copyRead, Piece.word_joinOr (fun he =>
    C.assigned_nonempty l (C.mem_copiesAt.mp hx).1 (List.map_eq_nil_iff.mp he))]
  simp [List.flatMap_map]

noncomputable def orderedChildren {K : Type*} [LinearOrder K] (key : V → K) (v : Node V) : List V :=
  sortOn key (C.history l v).toFinset.toList

theorem mem_orderedChildren {l : List (CopyId V)} {K : Type*} [LinearOrder K] {key : V → K} {v : Node V} {x : V} :
    x ∈ C.orderedChildren l key v ↔ x ∈ C.history l v := by
  unfold orderedChildren
  rw [(sortOn_perm ..).mem_iff, Finset.mem_toList, List.mem_toFinset]

theorem children_pairwise {K : Type*} [LinearOrder K] (key : V → K) (hkey : Function.Injective key)
    (v : Node V) : (C.orderedChildren l key v).Pairwise fun a b => key a < key b := by
  have hn := (sortOn_perm key (C.history l v).toFinset.toList).nodup_iff.mpr (Finset.nodup_toList _)
  exact ((sortOn_ordered key _).and hn).imp fun h => lt_of_le_of_ne h.1 (fun he => h.2 (hkey he))

theorem child_groups {K : Type*} [LinearOrder K] (key : V → K) (hkey : Function.Injective key)
    {i : ℕ} {u : V} (hn : l.Nodup) (hbin : ∀ i w, C.bin i w < C.preferred) :
    (C.byChild l key ⟨i + 1,u⟩).map Ticket.child =
      (C.orderedChildren l key ⟨i + 1,u⟩).flatMap (C.copiesAt l i) := by
  let v : Node V := ⟨i+1,u⟩
  let A := C.atNode l v
  have hinj : Set.InjOn (fun t : Ticket V => toLex (key t.child.node,t.child.serial)) {t | t ∈ A} := by
    intro x hx y hy he
    have h := congrArg ofLex he
    have h₀ := hkey (congrArg Prod.fst h)
    have h₁ := congrArg Prod.snd h
    have hxy : x.child = y.child := CopyId.same h₀ h₁
    have hN : ((C.tickets i [] (C.layer 0 i l)).map Ticket.child).Nodup := by
      rw [tickets_children]; exact C.layer_nodup 0 i hn
    apply (List.nodup_map_iff_inj_on ((C.tickets_pairwise _ _ _ (fun x _ => hbin ..)).imp
      (fun h he => h (congrArg (fun (t : Ticket V) => (t.above,t.slot)) he)))).mp hN _ ?_ _ ?_ hxy
    · simpa only [A, atNode, v, Nat.add_sub_cancel] using List.mem_of_mem_filter hx
    · simpa only [A, atNode, v, Nat.add_sub_cancel] using List.mem_of_mem_filter hy
  have he := group_sort (fun t : Ticket V => t.child.node) key (fun t => t.child.serial) A
    (C.orderedChildren l key v) (C.atNode_nodup l v hbin) (C.children_pairwise l key hkey _)
    (fun t ht => C.mem_orderedChildren.mpr (by rw [← C.atNode_labels]; exact List.mem_map_of_mem ht)) hinj
  unfold byChild
  rw [he, List.map_flatMap]
  apply List.flatMap_congr
  intro w hw
  rw [show (fun t : Ticket V => t.child.serial) = CopyId.serial ∘ Ticket.child from rfl, sortOn_map]
  congr 1
  have hwu : C.parent i w = u := by
    have h := C.mem_childHistory.mp (C.mem_orderedChildren.mp hw)
    obtain ⟨x, _, he, hp⟩ := h
    simpa only [v,Nat.add_sub_cancel,he] using hp
  have hfilter : A.filter (fun t => t.child.node = w) =
      (C.tickets i [] (C.layer 0 i l)).filter (fun t => t.child.node = w) := by
    dsimp only [A, atNode, v, Nat.add_sub_cancel]
    rw [List.filter_filter]
    refine List.filter_congr ?_
    intro t ht
    have he := C.ticket_above_node i ht
    by_cases h : t.child.node = w
    · simp [h,he,hwu]
    · simp [h]
  change List.map Ticket.child (A.filter (fun t => decide (t.child.node = w))) = _
  rw [hfilter, ← show ((fun x : CopyId V => decide (x.node = w)) ∘ Ticket.child) =
    (fun t : Ticket V => decide (t.child.node = w)) from rfl, ← List.filter_map, tickets_children]

end Routing

end DeterministicInsertion.Extension
