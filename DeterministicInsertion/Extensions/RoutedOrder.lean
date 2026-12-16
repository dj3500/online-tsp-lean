module

public import DeterministicInsertion.Extensions.CopyForest
public import DeterministicInsertion.Extensions.BatchCost

/-! The two readings of child copies at a node and their rearrangement cost. -/

@[expose] public section

open Finset
open scoped BigOperators Classical

namespace DeterministicInsertion.Extension

def sortOn {α β : Type*} [LinearOrder β] (key : α → β) (l : List α) : List α :=
  l.mergeSort (fun a b => key a ≤ key b)

theorem sortOn_perm {α β : Type*} [LinearOrder β] (key : α → β) (l : List α) :
    (sortOn key l).Perm l := List.mergeSort_perm _ _

theorem sortOn_ordered {α β : Type*} [LinearOrder β] (key : α → β) (l : List α) :
    (sortOn key l).Pairwise fun a b => key a ≤ key b := by
  have h := List.pairwise_mergeSort (le := fun a b : α => decide (key a ≤ key b))
    (fun a b c hab hbc => by
      simp only [decide_eq_true_eq] at hab hbc ⊢
      exact hab.trans hbc)
    (fun _ _ => by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total _ _) l
  exact h.imp fun h => of_decide_eq_true h

namespace Routing

variable {V : Type*} [DecidableEq V] (C : Routing V) (l : List (CopyId V))

def atNode (v : Node V) : List (Ticket V) :=
  (C.tickets (v.1 - 1) [] (C.layer 0 (v.1 - 1) l)).filter fun t => t.above.node = v.2

def ticketPosition (t : Ticket V) : ℕ ×ₗ ℕ := toLex (t.above.serial, t.slot)

def inSlots (v : Node V) : List (Ticket V) := sortOn ticketPosition (C.atNode l v)

def byChild {K : Type*} [LinearOrder K] (key : V → K) (v : Node V) : List (Ticket V) :=
  sortOn (fun t => toLex (key t.child.node, t.child.serial)) (C.atNode l v)

theorem ticket_above_node (i : ℕ) {past r : List (CopyId V)} {t : Ticket V}
    (ht : t ∈ C.tickets i past r) : t.above.node = C.parent i t.child.node := by
  obtain ⟨_,_,_,he⟩ := C.ticket_mem ht
  exact congrArg (fun t => t.above.node) he

theorem atNode_labels (v : Node V) : (C.atNode l v).map (fun t => t.child.node) = C.history l v := by
  let r := C.layer 0 (v.1 - 1) l
  let i := v.1 - 1
  let p := v.2
  change (((C.tickets i [] r).filter (fun t => t.above.node = p)).map
    (fun t => t.child.node)) = C.childHistory i p r
  have h (past r : List (CopyId V)) : (((C.tickets i past r).filter
      (fun t => t.above.node = p)).map (fun t => t.child.node)) = C.childHistory i p r := by
    induction r generalizing past with
    | nil => rfl
    | cons x r ih =>
      by_cases hp : C.parent i x.node = p
      · simp only [tickets, List.filter_cons, ticket, hp, decide_true, ite_true, List.map_cons]
        unfold childHistory
        simp only [List.filter_cons, hp, decide_true, ite_true, List.map_cons]
        exact congrArg (x.node :: ·) (ih (past ++ [x]))
      · change ((C.ticket i past x :: C.tickets i (past ++ [x]) r).filter _).map _ =
          C.childHistory i p (x :: r)
        have he : ¬ (C.ticket i past x).above.node = p := hp
        rw [List.filter_cons, decide_eq_false_iff_not.mpr he]
        change ((C.tickets i (past ++ [x]) r).filter _).map _ = _
        rw [ih]
        unfold childHistory
        simp [hp]
  exact h [] r

private theorem pairwise_inj {A B : Type*} {f : A → B} {l : List A}
    (h : l.Pairwise fun x y => f x ≠ f y) :
    ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y := by
  have h' : (l.map f).Nodup := List.pairwise_map.mpr h
  have hl : l.Nodup := h.imp fun he e => he (congrArg f e)
  exact (List.nodup_map_iff_inj_on hl).mp h'

theorem atNode_position_inj (v : Node V) (hbin : ∀ i w, C.bin i w < C.preferred) :
    Set.InjOn ticketPosition {x | x ∈ C.atNode l v} := by
  intro a ha b hb he
  have ha' := List.mem_filter.mp ha
  have hb' := List.mem_filter.mp hb
  have h₀ : a.above.node = b.above.node :=
    (of_decide_eq_true ha'.2).trans (of_decide_eq_true hb'.2).symm
  have hd := congrArg ofLex he
  have h₁ : a.above.serial = b.above.serial := congrArg Prod.fst hd
  have h₂ : a.slot = b.slot := congrArg Prod.snd hd
  have hab : a.above = b.above := by
    generalize ha : a.above = x at *
    generalize hb : b.above = y at *
    cases x; cases y
    congr
  exact pairwise_inj (C.tickets_pairwise _ _ _ (fun x _ => hbin _ x.node))
    a ha'.1 b hb'.1 (Prod.ext hab h₂)

theorem noOverflow_ticket {v : Node V} {t : Ticket V} (h : t ∈ C.atNode l v) (hv : C.excess l v = 0) :
    t.above.serial = 0 ∧ t.slot = C.bin (v.1 - 1) t.child.node := by
  let i := v.1 - 1
  let r := C.layer 0 i l
  have hmem := List.mem_filter.mp h
  obtain ⟨a,b,he,ht⟩ := C.ticket_mem hmem.1
  have hp : C.parent i t.child.node = v.2 :=
    (C.ticket_above_node i hmem.1).symm.trans (of_decide_eq_true hmem.2)
  let hist := C.childHistory i v.2 a
  have hhist : C.history l v =
      (hist ++ [t.child.node]) ++ C.childHistory i v.2 b := by
    unfold history
    change C.childHistory i v.2 r = _
    change r = a ++ t.child :: b at he
    rw [he, childHistory_append]
    simp [childHistory, hist, hp, List.append_assoc]
  have hzero : overflowUsed (C.bin i) (hist ++ [t.child.node]) = 0 := by
    have h := overflowUsed_mono_append (C.bin i) (hist ++ [t.child.node]) (C.childHistory i v.2 b)
    rw [← hhist] at h
    change _ ≤ C.excess l v at h
    omega
  have hfree : C.bin i t.child.node ∉ preferredUsed (C.bin i) hist := fun h =>
    by rw [overflowUsed_append_one, ite_eq_left h] at hzero; omega
  have ht' := congrArg (fun t => (t.above.serial,t.slot)) ht
  change (t.above.serial,t.slot) = localSlot (C.bin i) C.preferred C.overflow
    (C.childHistory i (C.parent i t.child.node) ([] ++ a)) t.child.node at ht'
  rw [hp,List.nil_append] at ht'
  change _ = localSlot _ _ _ hist _ at ht'
  rw [localSlot, ite_eq_right hfree] at ht'
  exact Prod.mk.inj ht'

theorem inSlots_eq_byChild {K : Type*} [LinearOrder K] (key : V → K) {v : Node V}
    (hbin : ∀ i x, C.bin i x < C.preferred) (hv : C.excess l v = 0)
    (hkey : Function.Injective key)
    (hord : ∀ a ∈ C.history l v, ∀ b ∈ C.history l v, key a < key b →
      C.bin (v.1 - 1) a < C.bin (v.1 - 1) b) :
    C.inSlots l v = C.byChild l key v := by
  let A := C.atNode l v
  have hperm : (C.inSlots l v).Perm (C.byChild l key v) :=
    (sortOn_perm ticketPosition A).trans (sortOn_perm _ A).symm
  have hsort : (C.byChild l key v).Pairwise fun a b => ticketPosition a ≤ ticketPosition b := by
    refine (sortOn_ordered _ _).imp_of_mem ?_
    intro a b ha hb h
    have haA := (sortOn_perm _ A).mem_iff.mp ha
    have hbA := (sortOn_perm _ A).mem_iff.mp hb
    have haH : a.child.node ∈ C.history l v := by rw [← C.atNode_labels]; exact List.mem_map_of_mem haA
    have hbH : b.child.node ∈ C.history l v := by rw [← C.atNode_labels]; exact List.mem_map_of_mem hbA
    have h₀ := C.noOverflow_ticket l haA hv
    have h₁ := C.noOverflow_ticket l hbA hv
    have hsame (he : key a.child.node = key b.child.node) : ticketPosition a ≤ ticketPosition b := by
      have he' : ticketPosition a = ticketPosition b := by
        unfold ticketPosition
        rw [h₀.1,h₁.1,h₀.2,h₁.2,hkey he]
      exact he'.le
    rcases h.lt_or_eq with h | h
    · rcases Prod.Lex.toLex_lt_toLex.mp h with h | ⟨h,hs⟩
      · have ht := hord _ haH _ hbH h
        exact (Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨h₀.1.trans h₁.1.symm,
          by rwa [h₀.2,h₁.2]⟩)).le
      · exact hsame h
    · exact hsame (congrArg (fun p => (ofLex p).1) h)
  refine List.Perm.eq_of_pairwise (le := fun a b => ticketPosition a ≤ ticketPosition b)
    (fun a b ha hb h₀ h₁ => C.atNode_position_inj l v hbin
      ((sortOn_perm ticketPosition A).mem_iff.mp ha) ((sortOn_perm _ A).mem_iff.mp hb) (le_antisymm h₀ h₁))
    (sortOn_ordered _ _) hsort hperm

theorem atNode_piece_count (v : Node V) (hbin : ∀ i x, C.bin i x < C.preferred) :
    (C.atNode l v).length ≤ C.preferred + C.excess l v := by
  have hcard : (preferredUsed (C.bin (v.1 - 1)) (C.history l v)).card ≤ C.preferred := by
    refine (Finset.card_le_card (t := range C.preferred) ?_).trans_eq (card_range _)
    intro p hp
    obtain ⟨x, _, rfl⟩ := (mem_preferredUsed _).mp hp
    exact mem_range.mpr (hbin ..)
  have hlen := congrArg List.length (C.atNode_labels l v)
  rw [List.length_map] at hlen
  rw [hlen]
  unfold excess overflowUsed
  omega

variable {Y : Type*} [PseudoMetricSpace Y]

def Piece.joinOr (default : Piece Y) : List (Piece Y) → Piece Y
  | [] => default
  | x :: r => x.join r

theorem routed_delta {K : Type*} [LinearOrder K] (key : V → K) (hkey : Function.Injective key)
    (v : Node V) (payload : Ticket V → Piece Y) (default : Piece Y) {r : ℝ} (hr : 0 ≤ r)
    (hbin : ∀ i x, C.bin i x < C.preferred)
    (hn : C.atNode l v ≠ [])
    (ordered : Prop) [Decidable ordered]
    (hord : ordered → ∀ a ∈ C.history l v, ∀ b ∈ C.history l v,
      key a < key b → C.bin (v.1 - 1) a < C.bin (v.1 - 1) b)
    (hdiam : ∀ x ∈ (Piece.joinOr default ((C.byChild l key v).map payload)).word,
      ∀ y ∈ (Piece.joinOr default ((C.byChild l key v).map payload)).word, dist x y ≤ 6 * r) :
    Piece.Δ (Piece.joinOr default ((C.byChild l key v).map payload))
      (Piece.joinOr default ((C.inSlots l v).map payload)) ≤
      6 * (C.preferred + 2 : ℝ) * r * ((if ordered then 0 else 1 : ℝ) + C.excess l v) := by
  let A := (C.byChild l key v).map payload
  let B := (C.inSlots l v).map payload
  have hp := ((sortOn_perm (fun t : Ticket V => toLex (key t.child.node, t.child.serial)) (C.atNode l v)).trans
    (sortOn_perm ticketPosition _).symm).map payload
  change A.Perm B at hp
  have hlen : A.length = (C.atNode l v).length :=
    (List.length_map _).trans (sortOn_perm _ _).length_eq
  let q : ℕ := if ordered then 0 else 1
  have hperm : ∃ (p p' : Piece Y) (ls ls' : List (Piece Y)),
      Piece.joinOr default A = p.join ls ∧ Piece.joinOr default B = p'.join ls' ∧
      (p :: ls).Perm (p' :: ls') ∧ (p :: ls).length ≤ C.preferred + C.excess l v := by
    cases he : A with
    | nil =>
      rw [he, List.length_nil] at hlen
      exact (hn (List.length_eq_zero_iff.mp hlen.symm)).elim
    | cons a r =>
      cases hb : B with
      | nil =>
        rw [he,hb] at hp
        have := hp.length_eq
        simp at this
      | cons b r' =>
        rw [he,hb] at hp
        refine ⟨a,b,r,r',rfl,rfl,hp,?_⟩
        rw [← he,hlen]
        exact C.atNode_piece_count l v hbin
  have hfix (h : q + C.excess l v = 0) : Piece.joinOr default A = Piece.joinOr default B := by
    have ho : ordered := by
      by_contra hn
      simp [q,hn] at h
    have hz : C.excess l v = 0 := by omega
    rw [show B = A by unfold A B; rw [C.inSlots_eq_byChild l key hbin hz hkey (hord ho)]]
  have h := local_rearrangement hr C.preferred q (C.excess l v) hfix hperm hdiam
  simpa only [q, Nat.cast_ite, Nat.cast_zero, Nat.cast_one] using h

end Routing

end DeterministicInsertion.Extension
