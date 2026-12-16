module

public import DeterministicInsertion.Extensions.BatchGuide

/-! The ordered packet reading agrees with the physical cell numbers. -/

@[expose] public section

open scoped Classical

namespace DeterministicInsertion.Extension

namespace Routing

variable {V Y : Type*} [DecidableEq V] (C : Routing V) (l : List (CopyId V))

def localPositions : ℕ → CopyId V → List (CopyId V × ℕ)
  | 0, x => [(x,0)]
  | i + 1, x =>
    (C.assigned l i x).flatMap fun t =>
      (localPositions i t.child).map fun a => (a.1, t.slot * C.radix ^ i + a.2)

def positions (h : ℕ) (u : V) : List (CopyId V × ℕ) :=
  (C.copiesAt l h u).flatMap fun x =>
    (C.localPositions l h x).map fun a => (a.1, x.serial * C.radix ^ h + a.2)

theorem localPositions_word (point : V → Y) (i : ℕ) {x : CopyId V}
    (hx : x ∈ C.layer 0 i l) :
    ((C.localPositions l i x).map (fun a => point a.1.node)) = (C.copyRead l point i x).word := by
  induction i generalizing x with
  | zero => rfl
  | succ i ih =>
    rw [localPositions, List.map_flatMap, copyRead, Piece.word_joinOr (fun he =>
      C.assigned_nonempty l hx (List.map_eq_nil_iff.mp he)), List.flatMap_map]
    apply List.flatMap_congr
    intro t ht
    rw [List.map_map]
    have ht' := (C.mem_assigned.mp ht).1
    have hm : t.child ∈ C.layer 0 i l := by
      rw [← C.tickets_children i [] (C.layer 0 i l)]
      exact List.mem_map_of_mem ht'
    exact ih hm

theorem positions_word (point : V → Y) (i : ℕ) {u : V} (hu : u ∈ C.active l i) :
    ((C.positions l i u).map (fun a => point a.1.node)) = (C.nodeRead l point ⟨i,u⟩).word := by
  have hne : C.copiesAt l i u ≠ [] := by
    obtain ⟨x,hx,rfl⟩ := C.mem_active.mp hu
    exact fun he => List.not_mem_nil (he ▸ C.mem_copiesAt.mpr ⟨hx,rfl⟩)
  rw [positions, List.map_flatMap, nodeRead, Piece.word_joinOr (fun he => hne (List.map_eq_nil_iff.mp he)),
    List.flatMap_map]
  exact List.flatMap_congr fun x hx => by
    rw [List.map_map]
    exact C.localPositions_word l point i (C.mem_copiesAt.mp hx).1

theorem localPositions_lt (i : ℕ) (x : CopyId V) (hQ : 0 < C.overflow)
    (hbin : ∀ i w, C.bin i w < C.preferred) {a : CopyId V × ℕ}
    (ha : a ∈ C.localPositions l i x) : a.2 < C.radix ^ i := by
  induction i generalizing x a with
  | zero =>
    obtain rfl := List.mem_singleton.mp ha
    norm_num
  | succ i ih =>
    obtain ⟨t,ht,ha⟩ := List.mem_flatMap.mp ha
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ha
    have h := ih _ hz
    have ht' := C.ticket_slot_lt (C.mem_assigned.mp ht).1 hQ (fun q _ => hbin ..)
    calc
      _ < t.slot * C.radix ^ i + C.radix ^ i := Nat.add_lt_add_left h _
      _ = (t.slot + 1) * C.radix ^ i := by ring
      _ ≤ C.radix ^ i.succ := by
        rw [pow_succ']
        exact Nat.mul_le_mul_right _ ht'

private theorem pairwise_of_unique_sort {α : Type*} {key : α → ℕ} {l : List α}
    (h : l.Pairwise fun a b => key a ≠ key b) :
    (sortOn key l).Pairwise fun a b => key a < key b := by
  have hn : (l.map key).Nodup := List.pairwise_map.mpr h
  have hn' := ((sortOn_perm key l).map key).nodup_iff.mpr hn
  exact ((sortOn_ordered key l).and (List.pairwise_map.mp hn')).imp fun h => lt_of_le_of_ne h.1 h.2

private theorem assigned_strict (i : ℕ) (x : CopyId V) (hbin : ∀ i w, C.bin i w < C.preferred) :
    (C.assigned l i x).Pairwise fun a b => a.slot < b.slot := by
  apply pairwise_of_unique_sort
  refine ((C.tickets_pairwise _ _ _ (fun x _ => hbin ..)).filter _).imp_of_mem ?_
  intro a b ha hb h he
  have ha' := of_decide_eq_true (List.mem_filter.mp ha).2
  have hb' := of_decide_eq_true (List.mem_filter.mp hb).2
  exact h (Prod.ext (ha'.trans hb'.symm) he)

theorem localPositions_ordered (i : ℕ) (x : CopyId V) (hQ : 0 < C.overflow)
    (hbin : ∀ i w, C.bin i w < C.preferred) :
    (C.localPositions l i x).Pairwise fun a b => a.2 < b.2 := by
  induction i generalizing x with
  | zero => simp [localPositions]
  | succ i ih =>
    rw [localPositions,List.pairwise_flatMap]
    refine ⟨?_, ?_⟩
    · intro t _
      exact List.pairwise_map.mpr ((ih t.child).imp fun h => Nat.add_lt_add_left h _)
    · refine (C.assigned_strict l i x hbin).imp ?_
      intro t u h a ha b hb
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ha
      obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hb
      have ha' := C.localPositions_lt l i _ hQ hbin hz
      calc
        _ < (t.slot + 1) * C.radix ^ i := by rw [Nat.add_mul, one_mul]; exact Nat.add_lt_add_left ha' _
        _ ≤ u.slot * C.radix ^ i := Nat.mul_le_mul_right _ h
        _ ≤ _ := Nat.le_add_right _ _

theorem positions_ordered (h : ℕ) (p : V) (hn : l.Nodup) (hQ : 0 < C.overflow)
    (hbin : ∀ i w, C.bin i w < C.preferred) :
    (C.positions l h p).Pairwise fun a b => a.2 < b.2 := by
  rw [positions,List.pairwise_flatMap]
  refine ⟨?_, ?_⟩
  · intro x _
    exact List.pairwise_map.mpr ((C.localPositions_ordered l h x hQ hbin).imp fun h => Nat.add_lt_add_left h _)
  · refine (C.copySerial_strict l hn).imp ?_
    intro t u h₀ a ha b hb
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ha
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hb
    have ha' := C.localPositions_lt l h _ hQ hbin hz
    calc
      _ < (t.serial + 1) * C.radix ^ h := by rw [Nat.add_mul, one_mul]; exact Nat.add_lt_add_left ha' _
      _ ≤ u.serial * C.radix ^ h := Nat.mul_le_mul_right _ h₀
      _ ≤ _ := Nat.le_add_right _ _

theorem localPositions_hits (i : ℕ) (a : CopyId V) (ha : a ∈ l) :
    ∃ x ∈ C.layer 0 i l, ∃ n, (a,n) ∈ C.localPositions l i x := by
  induction i with
  | zero => exact ⟨a,ha,0,List.mem_cons_self⟩
  | succ i ih =>
    obtain ⟨x,hx,n,hn⟩ := ih
    rw [← C.tickets_children i [] (C.layer 0 i l), List.mem_map] at hx
    obtain ⟨t,ht,rfl⟩ := hx
    have ht' := C.above_mem_parents ht
    refine ⟨t.above, by simpa only [layer,zero_add] using ht', t.slot * C.radix ^ i + n, ?_⟩
    exact List.mem_flatMap.mpr ⟨t, C.mem_assigned.mpr ⟨ht,rfl⟩, List.mem_map.mpr ⟨_,hn,rfl⟩⟩

theorem localPositions_cell (i d : ℕ) {x : CopyId V} {m : ℕ}
    (hx : (x,some m) ∈ C.cells i d (C.layer 0 i l))
    {a : CopyId V × ℕ} (ha : a ∈ C.localPositions l i x) :
    (a.1,some (m * C.radix ^ i + a.2)) ∈ C.cells 0 (i+d) l := by
  induction i generalizing d x m a with
  | zero =>
    obtain rfl := List.mem_singleton.mp ha
    simpa [layer] using hx
  | succ i ih =>
    obtain ⟨t,ht,ha⟩ := List.mem_flatMap.mp ha
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ha
    obtain ⟨ht',he⟩ := C.mem_assigned.mp ht
    let ps := C.parents i (C.layer 0 i l)
    let above := C.cells (i+1) d ps
    have hmem : (t.above,some m) ∈ above := by
      rw [he]
      simpa only [above,ps,layer,zero_add] using hx
    have hfind : above.find? (fun p => p.1 = t.above) = some (t.above,some m) := by
      have hn : (above.map Prod.fst).Nodup := by
        rw [C.cells_keys]; exact firstCopies_nodup _ _
      have hf : (above.find? fun p => p.1 = t.above).isSome = true :=
        List.find?_isSome.mpr ⟨_,hmem,by simp⟩
      cases h' : above.find? (fun p => p.1 = t.above) with
      | none => simp [h'] at hf
      | some r =>
        have hr := List.mem_of_find?_eq_some h'
        have hh := List.find?_some h'
        have hre : r.1 = t.above := of_decide_eq_true hh
        have hN : above.Nodup := hn.of_map
        rw [(List.nodup_map_iff_inj_on hN).mp hn _ hr _ hmem hre]
    have hx' : (t.child, some (m * C.radix + t.slot)) ∈ C.cells i (d+1) (C.layer 0 i l) := by
      refine List.mem_map.mpr ⟨t,ht',?_⟩
      simp [above,ps] at hfind ⊢
      simp [hfind]
    have h := ih (d+1) hx' hz
    rw [show i + (d+1) = i+1+d by omega] at h
    change (z.1, some (m * C.radix ^ (i+1) + (t.slot * C.radix ^ i + z.2))) ∈ _
    convert h using 3
    rw [pow_succ]
    ring

theorem positions_cell (h : ℕ) (p : V) {a : CopyId V × ℕ} (ha : a ∈ C.positions l h p) :
    (a.1,some a.2) ∈ C.cells 0 h l := by
  obtain ⟨x,hx,ha⟩ := List.mem_flatMap.mp ha
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ha
  have hm := (C.mem_copiesAt.mp hx).1
  have hx' : (x,some x.serial) ∈ C.cells h 0 (C.layer 0 h l) := List.mem_map.mpr ⟨x,hm,rfl⟩
  simpa only [Nat.add_zero] using C.localPositions_cell l h 0 hx' hz

theorem positions_hits (h : ℕ) (p : V) (hroot : C.active l h = {p}) {a : CopyId V} (ha : a ∈ l) :
    ∃ n, (a,n) ∈ C.positions l h p := by
  obtain ⟨x,hx,n,hn⟩ := C.localPositions_hits l h a ha
  have h : x.node ∈ C.active l h := C.mem_active.mpr ⟨x,hx,rfl⟩
  rw [hroot,Finset.mem_singleton] at h
  exact ⟨x.serial * C.radix ^ _ + n,List.mem_flatMap.mpr
    ⟨x,C.mem_copiesAt.mpr ⟨hx,h⟩,List.mem_map.mpr ⟨_,hn,rfl⟩⟩⟩

theorem positions_perm (h : ℕ) (p : V) (hroot : C.active l h = {p})
    (hn : l.Nodup) (hQ : 0 < C.overflow) (hbin : ∀ i w, C.bin i w < C.preferred) :
    ((C.positions l h p).map Prod.fst).Perm l := by
  have hN : ((C.cells 0 h l).map Prod.fst).Nodup := by rw [C.cells_keys]; exact hn
  have hUnique : Set.InjOn Prod.fst {a | a ∈ C.cells 0 h l} :=
    fun _ ha _ hb he => (List.nodup_map_iff_inj_on hN.of_map).mp hN _ ha _ hb he
  have hPN : ((C.positions l h p).map Prod.fst).Nodup := by
    apply List.pairwise_map.mpr
    refine (C.positions_ordered l h p hn hQ hbin).imp_of_mem ?_
    intro a b ha hb hlt he
    have h := hUnique (C.positions_cell l h p ha) (C.positions_cell l h p hb) he
    have he := Option.some.inj (congrArg Prod.snd h)
    exact ne_of_lt hlt he
  refine (List.perm_ext_iff_of_nodup hPN hn).mpr fun a => ?_
  constructor
  · intro hm
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hm
    rw [← C.cells_keys 0 h l]
    exact List.mem_map_of_mem (C.positions_cell l h p hb)
  · intro ha
    obtain ⟨n,hn⟩ := C.positions_hits l h p hroot ha
    exact List.mem_map_of_mem hn

def sortedCells (h : ℕ) : List (CopyId V × ℕ) :=
  sortOn Prod.snd ((C.cells 0 h l).filterMap fun p => p.2.map (p.1, ·))

theorem sortedCells_eq (h : ℕ) (p : V) (hn : l.Nodup)
    (htop : ∀ a ∈ C.layer 0 h l, a.node = p)
    (hQ : 0 < C.overflow) (hbin : ∀ i w, C.bin i w < C.preferred) :
    C.sortedCells l h = C.positions l h p := by
  let r := C.positions l h p
  let z := C.cells 0 h l
  let f (a : CopyId V × ℕ) := (a.1,some a.2)
  have hr := C.positions_ordered l h p hn hQ hbin
  have hz : (z.map Prod.fst).Nodup := by rw [C.cells_keys]; exact hn
  have huniq : Set.InjOn Prod.fst {a | a ∈ z} :=
    (List.nodup_map_iff_inj_on hz.of_map).mp hz
  have hf : Function.Injective f := fun a b he =>
    Prod.ext (congrArg (fun p : CopyId V × Option ℕ => p.1) he)
      (Option.some.inj (congrArg Prod.snd he))
  have hperm : (r.map f).Perm z := by
    apply (List.perm_ext_iff_of_nodup (hr.nodup.map hf) hz.of_map).mpr
    intro a
    constructor
    · rintro ha
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
      exact C.positions_cell l h p hb
    · intro ha
      have hm := List.mem_map_of_mem (f := Prod.fst) ha
      change a.1 ∈ (C.cells 0 h l).map Prod.fst at hm
      rw [C.cells_keys] at hm
      obtain ⟨x,hx,m,hm⟩ := C.localPositions_hits l h a.1 hm
      let b := (a.1, x.serial * C.radix ^ h + m)
      have hb : b ∈ r := List.mem_flatMap.mpr ⟨x,C.mem_copiesAt.mpr ⟨hx,htop x hx⟩,
        List.mem_map.mpr ⟨(a.1,m),hm,rfl⟩⟩
      have he : f b = a := huniq (C.positions_cell l h p hb) ha rfl
      exact List.mem_map.mpr ⟨b,hb,he⟩
  have hp := hperm.filterMap (fun a => a.2.map (a.1, ·))
  rw [List.filterMap_map] at hp
  change (r.filterMap (some : CopyId V × ℕ → _)).Perm _ at hp
  rw [List.filterMap_some] at hp
  have hsorted := sortOn_ordered Prod.snd (z.filterMap fun a => a.2.map (a.1, ·))
  have he := (sortOn_perm Prod.snd _).trans hp.symm
  apply List.Perm.eq_of_pairwise (le := fun (a b : CopyId V × ℕ) => a.2 ≤ b.2) _ _ _ he
  · intro a b ha hb hab hba
    have hnr : (r.map Prod.snd).Nodup := List.pairwise_map.mpr (hr.imp fun h => ne_of_lt h)
    exact (List.nodup_map_iff_inj_on hnr.of_map).mp hnr _ (he.mem_iff.mp ha) _
      hb (Nat.le_antisymm hab hba)
  · exact hsorted
  · exact hr.imp fun h => h.le

end Routing

end DeterministicInsertion.Extension
