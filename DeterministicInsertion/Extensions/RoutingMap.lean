module

public import DeterministicInsertion.Extensions.BatchPositions
public import DeterministicInsertion.RecordedTree

/-! Old grouped routes and cell numbers are unchanged by extension of the guide. -/

@[expose] public section

namespace DeterministicInsertion.Extension

def CopyId.map {V W : Type*} (f : V → W) (x : CopyId V) : CopyId W := ⟨f x.node,x.serial⟩

theorem CopyId.map_inj {V W : Type*} {f : V → W} (hf : Function.Injective f) :
    Function.Injective (CopyId.map f) :=
  fun _ _ h => CopyId.same (hf (congrArg CopyId.node h)) (congrArg (fun x : CopyId W => x.serial) h)

def Ticket.map {V W : Type*} (f : V → W) (t : Ticket V) : Ticket W :=
  ⟨t.child.map f,t.above.map f,t.slot⟩

namespace Routing

variable {V W : Type*} [DecidableEq V] [DecidableEq W]

structure Hom (C : Routing V) (D : Routing W) (f : V → W) : Prop where
  inj : Function.Injective f
  preferred : D.preferred = C.preferred
  overflow : D.overflow = C.overflow
  parent : ∀ i x, D.parent i (f x) = f (C.parent i x)
  bin : ∀ i x, D.bin i (f x) = C.bin i x

variable {C : Routing V} {D : Routing W} {f : V → W} (H : C.Hom D f)

include H

theorem Hom.childHistory_map (i : ℕ) (u : V) (l : List (CopyId V)) :
    D.childHistory i (f u) (l.map (CopyId.map f)) = (C.childHistory i u l).map f := by
  unfold childHistory
  rw [List.filter_map, List.map_map, List.map_map]
  congr 1
  refine List.filter_congr fun x _ => ?_
  change decide (D.parent i (f x.node) = f u) = decide (C.parent i x.node = u)
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, H.parent, H.inj.eq_iff]

theorem Hom.ticket_map (i : ℕ) (l : List (CopyId V)) (x : CopyId V) :
    D.ticket i (l.map (CopyId.map f)) (x.map f) = (C.ticket i l x).map f := by
  have h (u : V) : preferredUsed (D.bin i) ((C.childHistory i u l).map f) =
      preferredUsed (C.bin i) (C.childHistory i u l) := by
    unfold preferredUsed
    rw [List.map_map]
    have he : D.bin i ∘ f = C.bin i := funext (H.bin i)
    rw [he]
  have h' (u : V) : overflowUsed (D.bin i) ((C.childHistory i u l).map f) =
      overflowUsed (C.bin i) (C.childHistory i u l) := by rw [overflowUsed, overflowUsed, h, List.length_map]
  unfold ticket Ticket.map
  simp only [CopyId.map,H.parent,H.childHistory_map,H.preferred,H.overflow]
  simp only [localSlot,H.bin,h,h']

theorem Hom.tickets_map (i : ℕ) (past l : List (CopyId V)) :
    D.tickets i (past.map (CopyId.map f)) (l.map (CopyId.map f)) =
      (C.tickets i past l).map (Ticket.map f) := by
  induction l generalizing past with
  | nil => rfl
  | cons x l ih =>
    simp only [List.map_cons,tickets,H.ticket_map]
    have h := ih (past ++ [x])
    rw [List.map_append,List.map_cons,List.map_nil] at h
    rw [h]

omit H in
theorem firstCopies_map {V W : Type*} [DecidableEq V] [DecidableEq W] (f : V → W)
    (hf : Function.Injective f) (seen l : List (CopyId V)) :
    firstCopies (seen.map (CopyId.map f)) (l.map (CopyId.map f)) =
      (firstCopies seen l).map (CopyId.map f) := by
  induction l generalizing seen with
  | nil => rfl
  | cons x l ih =>
    have h : x.map f ∈ seen.map (CopyId.map f) ↔ x ∈ seen := List.mem_map_of_injective (CopyId.map_inj hf)
    by_cases hx : x ∈ seen
    · simp only [List.map_cons,firstCopies,ite_eq_left hx,ite_eq_left (h.mpr hx),ih]
    · simp only [List.map_cons,firstCopies,ite_eq_right hx,ite_eq_right (not_congr h |>.mpr hx)]
      exact congrArg (x.map f :: ·) (ih (x :: seen))

theorem Hom.parents_map (i : ℕ) (l : List (CopyId V)) :
    D.parents i (l.map (CopyId.map f)) = (C.parents i l).map (CopyId.map f) := by
  unfold parents
  have ht := H.tickets_map i [] l
  rw [List.map_nil] at ht
  rw [ht, List.map_map]
  change firstCopies [] ((C.tickets i [] l).map (CopyId.map f ∘ Ticket.above)) = _
  rw [← List.map_map]
  exact firstCopies_map f H.inj [] _

def mapCell (f : V → W) (a : CopyId V × Option ℕ) : CopyId W × Option ℕ := (a.1.map f, a.2)

theorem Hom.cells_map (i d : ℕ) (l : List (CopyId V)) :
    D.cells i d (l.map (CopyId.map f)) = (C.cells i d l).map (mapCell f) := by
  induction d generalizing i l with
  | zero => simp [cells,List.map_map,mapCell,Function.comp_def,CopyId.map]
  | succ d ih =>
    simp only [cells,H.parents_map,ih,List.map_map]
    have ht := H.tickets_map i [] l
    rw [List.map_nil] at ht
    rw [ht,List.map_map]
    apply List.map_congr_left
    intro t ht
    simp only [mapCell,Function.comp_apply,radix,H.preferred,H.overflow]
    have he : ((fun p : CopyId W × Option ℕ => decide (p.1 = (t.map f).above)) ∘ mapCell f) =
        (fun p : CopyId V × Option ℕ => decide (p.1 = t.above)) := by
      funext a
      change decide (a.1.map f = t.above.map f) = decide (a.1 = t.above)
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq, (CopyId.map_inj H.inj).eq_iff]
    rw [List.find?_map,he]
    cases (C.cells (i+1) d (C.parents i l)).find? (fun p => p.1 = t.above) <;> rfl

theorem Hom.layer_map (i d : ℕ) (l : List (CopyId V)) :
    D.layer i d (l.map (CopyId.map f)) = (C.layer i d l).map (CopyId.map f) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change D.parents (i + d) (D.layer i d (l.map (CopyId.map f))) =
      (C.parents (i + d) (C.layer i d l)).map (CopyId.map f)
    rw [ih,H.parents_map]

private theorem Hom.filter_node (u : V) (l : List (CopyId V)) :
    (l.map (CopyId.map f)).filter (fun a => a.node = f u) =
      (l.filter (fun a => a.node = u)).map (CopyId.map f) := by
  rw [List.filter_map]
  congr 1
  refine List.filter_congr fun a _ => ?_
  apply Bool.eq_iff_iff.mpr
  simp only [Function.comp_apply,CopyId.map,decide_eq_true_eq,H.inj.eq_iff]

theorem Hom.copiesAt_map (i : ℕ) (u : V) (l : List (CopyId V)) :
    D.copiesAt (l.map (CopyId.map f)) i (f u) = (C.copiesAt l i u).map (CopyId.map f) := by
  rw [copiesAt,H.layer_map,H.filter_node,← sortOn_map]
  rfl

theorem Hom.assigned_map (i : ℕ) (x : CopyId V) (l : List (CopyId V)) :
    D.assigned (l.map (CopyId.map f)) i (x.map f) = (C.assigned l i x).map (Ticket.map f) := by
  rw [assigned,H.layer_map]
  have ht := H.tickets_map i [] (C.layer 0 i l)
  rw [List.map_nil] at ht
  rw [ht,List.filter_map,← sortOn_map]
  unfold assigned
  have he : ((fun t : Ticket W => decide (t.above = x.map f)) ∘ Ticket.map f) =
      (fun t : Ticket V => decide (t.above = x)) := by
    funext t
    apply Bool.eq_iff_iff.mpr
    simp only [Function.comp_apply,Ticket.map,decide_eq_true_eq,(CopyId.map_inj H.inj).eq_iff]
  rw [he]
  rfl

def mapPosition (f : V → W) (a : CopyId V × ℕ) : CopyId W × ℕ := (a.1.map f, a.2)

theorem Hom.localPositions_map (i : ℕ) (x : CopyId V) (l : List (CopyId V)) :
    D.localPositions (l.map (CopyId.map f)) i (x.map f) =
      (C.localPositions l i x).map (mapPosition f) := by
  induction i generalizing x with
  | zero => rfl
  | succ i ih =>
    rw [localPositions,localPositions,H.assigned_map,List.map_flatMap,List.flatMap_map]
    apply List.flatMap_congr
    intro t ht
    simp only [Ticket.map, ih, List.map_map,
      show D.radix = C.radix by unfold radix; rw [H.preferred,H.overflow]]
    rfl

theorem Hom.positions_map (i : ℕ) (u : V) (l : List (CopyId V)) :
    D.positions (l.map (CopyId.map f)) i (f u) =
      (C.positions l i u).map (mapPosition f) := by
  rw [positions,positions,H.copiesAt_map,List.map_flatMap,List.flatMap_map]
  apply List.flatMap_congr
  intro x hx
  rw [H.localPositions_map i x]
  simp only [List.map_map,
    show D.radix = C.radix by unfold radix; rw [H.preferred,H.overflow]]
  rfl

end Routing

end DeterministicInsertion.Extension
