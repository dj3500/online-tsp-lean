module

public import DeterministicInsertion.Extensions.Slots

/-!
# Persistent routing through a grouped array tree

A copy is identified by its node and its number at that node. Each layer
routes child copies in creation order. The first occurrence of a parent copy
is its creation event, so the parent stream also grows by appending.
-/

@[expose] public section

namespace DeterministicInsertion.Extension

structure CopyId (V : Type*) where
  node : V
  serial : ℕ
  deriving DecidableEq

theorem CopyId.same {V : Type*} {a b : CopyId V} (hn : a.node = b.node) (hs : a.serial = b.serial) :
    a = b := by
  cases a; cases b
  congr

structure Routing (V : Type*) where
  preferred : ℕ
  overflow : ℕ
  parent : ℕ → V → V
  bin : ℕ → V → ℕ

structure Ticket (V : Type*) where
  child : CopyId V
  above : CopyId V
  slot : ℕ

namespace Routing

variable {V : Type*} [DecidableEq V] (C : Routing V)

def radix : ℕ := C.preferred + C.overflow

def childHistory (i : ℕ) (p : V) (past : List (CopyId V)) : List V :=
  (past.filter fun c => C.parent i c.node = p).map CopyId.node

theorem childHistory_append (i : ℕ) (p : V) (l r : List (CopyId V)) :
    C.childHistory i p (l ++ r) = C.childHistory i p l ++ C.childHistory i p r := by
  simp [childHistory, List.filter_append, List.map_append]

theorem mem_childHistory {i : ℕ} {p v : V} {l : List (CopyId V)} :
    v ∈ C.childHistory i p l ↔ ∃ x ∈ l, x.node = v ∧ C.parent i x.node = p := by
  simpa only [childHistory, List.mem_map, List.mem_filter, decide_eq_true_eq] using
    (show (∃ x, (x ∈ l ∧ C.parent i x.node = p) ∧ x.node = v) ↔ _ by
      constructor
      · rintro ⟨x, ⟨hx, h⟩, rfl⟩
        exact ⟨x,hx,rfl,h⟩
      · rintro ⟨x,hx,rfl,h⟩
        exact ⟨x,⟨hx,h⟩,rfl⟩)

def ticket (i : ℕ) (past : List (CopyId V)) (x : CopyId V) : Ticket V :=
  let p := C.parent i x.node
  let loc := localSlot (C.bin i) C.preferred C.overflow (C.childHistory i p past) x.node
  ⟨x, ⟨p, loc.1⟩, loc.2⟩

def tickets (i : ℕ) (past : List (CopyId V)) : List (CopyId V) → List (Ticket V)
  | [] => []
  | x :: r => C.ticket i past x :: tickets i (past ++ [x]) r

theorem tickets_append (i : ℕ) (past l r : List (CopyId V)) :
    C.tickets i past (l ++ r) = C.tickets i past l ++ C.tickets i (past ++ l) r := by
  induction l generalizing past with
  | nil => simp [tickets]
  | cons x l ih => simp only [List.cons_append, tickets, ih, List.append_assoc, List.nil_append]

theorem tickets_children (i : ℕ) (past l : List (CopyId V)) :
    (C.tickets i past l).map Ticket.child = l := by
  induction l generalizing past with
  | nil => rfl
  | cons x l ih => simp only [tickets, List.map_cons, ticket, ih]

theorem ticket_mem {i : ℕ} {l past : List (CopyId V)} {t : Ticket V} (h : t ∈ C.tickets i past l) :
    ∃ a b, l = a ++ t.child :: b ∧ t = C.ticket i (past ++ a) t.child := by
  induction l generalizing past with
  | nil => exact (List.not_mem_nil h).elim
  | cons x l ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨[], l, rfl, by rw [List.append_nil]; rfl⟩
    · obtain ⟨a,b,he,ht⟩ := ih h
      exact ⟨x :: a, b, by rw [he]; rfl, by simpa only [List.append_assoc, List.singleton_append] using ht⟩

theorem ticket_slot_lt {i : ℕ} {l past : List (CopyId V)} {t : Ticket V}
    (h : t ∈ C.tickets i past l) (hQ : 0 < C.overflow)
    (hU : ∀ x ∈ l, C.bin i x.node < C.preferred) : t.slot < C.radix := by
  obtain ⟨a,b,he,ht⟩ := C.ticket_mem h
  have hm : t.child ∈ l := he.symm ▸ List.mem_append_right a List.mem_cons_self
  rw [ht]
  exact (localSlot_in_bounds _ hQ (hU _ hm) _).2

theorem tickets_pairwise (i : ℕ) (past l : List (CopyId V))
    (hU : ∀ x ∈ l, C.bin i x.node < C.preferred) :
    (C.tickets i past l).Pairwise fun a b => (a.above, a.slot) ≠ (b.above, b.slot) := by
  induction l generalizing past with
  | nil => exact List.Pairwise.nil
  | cons x l ih =>
    refine List.pairwise_cons.mpr ⟨?_, ih _ (fun y hy => hU y (List.mem_cons_of_mem _ hy))⟩
    intro t ht he
    obtain ⟨a,b,hl,hr⟩ := C.ticket_mem ht
    have hpa : C.parent i x.node = C.parent i t.child.node := by
      have h := congrArg (fun q : CopyId V × ℕ => q.1.node) he
      rw [hr] at h
      exact h
    have hm : t.child ∈ x :: l := List.mem_cons_of_mem _ (hl.symm ▸ List.mem_append_right a List.mem_cons_self)
    have hh : C.childHistory i (C.parent i x.node) ((past ++ [x]) ++ a) =
        C.childHistory i (C.parent i x.node) past ++ x.node ::
          C.childHistory i (C.parent i x.node) a := by
      simp [childHistory, List.filter_append, List.map_append]
    have hloc := localSlot_distinct (C.bin i) (Q := C.overflow) (hU _ List.mem_cons_self) (hU _ hm)
      (C.childHistory i (C.parent i x.node) past) (C.childHistory i (C.parent i x.node) a)
    have hser := congrArg (fun p : CopyId V × ℕ => p.1.serial) he
    have hslot := congrArg Prod.snd he
    rw [hr] at hser hslot
    simp only [ticket] at hser hslot
    rw [← hpa, hh] at hser hslot
    exact hloc (Prod.ext hser hslot)

def firstCopies (seen : List (CopyId V)) : List (CopyId V) → List (CopyId V)
  | [] => []
  | x :: r => if x ∈ seen then firstCopies seen r else x :: firstCopies (x :: seen) r

theorem firstCopies_mem (l seen : List (CopyId V)) (x : CopyId V) :
    x ∈ firstCopies seen l ↔ x ∈ l ∧ x ∉ seen := by
  induction l generalizing seen with
  | nil => simp [firstCopies]
  | cons y l ih =>
    by_cases h : y ∈ seen
    · rw [firstCopies, ite_eq_left h, ih]
      simp only [List.mem_cons]
      constructor
      · exact fun ⟨hl, hs⟩ => ⟨Or.inr hl, hs⟩
      · rintro ⟨rfl | hl, hn⟩
        · exact (hn h).elim
        · exact ⟨hl, hn⟩
    · rw [firstCopies, ite_eq_right h]
      simp only [List.mem_cons, ih]
      by_cases he : x = y
      · subst x
        simp [h]
      · simp [he]

theorem firstCopies_nodup (l seen : List (CopyId V)) : (firstCopies seen l).Nodup := by
  induction l generalizing seen with
  | nil => simp [firstCopies]
  | cons x l ih =>
    by_cases hx : x ∈ seen
    · rw [firstCopies, ite_eq_left hx]
      exact ih _
    · rw [firstCopies, ite_eq_right hx]
      exact List.nodup_cons.mpr ⟨fun hm => ((firstCopies_mem ..).mp hm).2 List.mem_cons_self, ih _⟩

theorem firstCopies_prefix (seen l r : List (CopyId V)) : firstCopies seen l <+: firstCopies seen (l ++ r) := by
  induction l generalizing seen with
  | nil => exact List.nil_prefix
  | cons x l ih =>
    by_cases hx : x ∈ seen
    · simpa only [List.cons_append, firstCopies, ite_eq_left hx] using ih seen
    · simp only [List.cons_append, firstCopies, ite_eq_right hx]
      obtain ⟨suffix, he⟩ := ih (x :: seen)
      exact ⟨suffix, by simp only [List.cons_append, he]⟩

def parents (i : ℕ) (l : List (CopyId V)) : List (CopyId V) :=
  firstCopies [] ((C.tickets i [] l).map Ticket.above)

theorem parents_prefix {i : ℕ} {l r : List (CopyId V)} (h : l <+: r) :
    C.parents i l <+: C.parents i r := by
  obtain ⟨s,rfl⟩ := h
  unfold parents
  rw [tickets_append, List.map_append]
  exact firstCopies_prefix _ _ _

theorem above_mem_parents {i : ℕ} {l : List (CopyId V)} {t : Ticket V}
    (ht : t ∈ C.tickets i [] l) : t.above ∈ C.parents i l :=
  (firstCopies_mem ..).mpr ⟨List.mem_map_of_mem ht, List.not_mem_nil⟩

def cells (i : ℕ) (depth : ℕ) (l : List (CopyId V)) : List (CopyId V × Option ℕ) :=
  match depth with
  | 0 => l.map (fun x => (x, some x.serial))
  | depth + 1 =>
    let ps := C.parents i l
    let coarse := cells (i + 1) depth ps
    (C.tickets i [] l).map fun t =>
      (t.child, ((coarse.find? (fun p => p.1 = t.above)).bind Prod.snd).map (fun c => c * C.radix + t.slot))

theorem cells_keys (i d : ℕ) (l : List (CopyId V)) : (C.cells i d l).map Prod.fst = l := by
  cases d with
  | zero => simp [cells, Function.comp_def]
  | succ d => simpa [cells, Function.comp_def] using C.tickets_children i [] l

private theorem find_prefix {α : Type*} {f : α → Bool} {l r : List α} (h : l <+: r)
    (hfound : ∃ a ∈ l, f a = true) : r.find? f = l.find? f := by
  obtain ⟨s,rfl⟩ := h
  rw [List.find?_append]
  cases he : l.find? f with
  | none => exact ((List.find?_eq_none.mp he) _ hfound.choose_spec.1 hfound.choose_spec.2).elim
  | some a => rfl

theorem cells_prefix (i d : ℕ) {l r : List (CopyId V)} (h : l <+: r) :
    C.cells i d l <+: C.cells i d r := by
  induction d generalizing i l r with
  | zero => exact h.map _
  | succ d ih =>
    have hup := ih (i + 1) (C.parents_prefix (i := i) h)
    obtain ⟨s,rfl⟩ := h
    simp only [cells, tickets_append, List.map_append]
    let a := C.cells (i + 1) d (C.parents i l)
    let b := C.cells (i + 1) d (C.parents i (l ++ s))
    have he (t : Ticket V) (ht : t ∈ C.tickets i [] l) :
        b.find? (fun p => p.1 = t.above) = a.find? (fun p => p.1 = t.above) := by
      apply find_prefix hup
      have hm := C.above_mem_parents ht
      rw [← C.cells_keys (i + 1) d (C.parents i l)] at hm
      obtain ⟨x,hx,h⟩ := List.mem_map.mp hm
      exact ⟨x,hx,by simp [h]⟩
    have hmap : ((C.tickets i [] l).map fun t => (t.child,
        ((b.find? (fun p => p.1 = t.above)).bind Prod.snd).map (fun c => c * C.radix + t.slot))) =
        ((C.tickets i [] l).map fun t => (t.child,
        ((a.find? (fun p => p.1 = t.above)).bind Prod.snd).map (fun c => c * C.radix + t.slot))) :=
      List.map_congr_left (fun t ht => by rw [he t ht])
    rw [hmap]
    exact List.prefix_append _ _

def climb (i : ℕ) : ℕ → V → V
  | 0, v => v
  | d + 1, v => climb (i + 1) d (C.parent i v)

theorem parents_origin {i : ℕ} {l : List (CopyId V)} {a : CopyId V} (ha : a ∈ C.parents i l) :
    ∃ x ∈ l, a.node = C.parent i x.node := by
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ((firstCopies_mem ..).mp ha).1
  obtain ⟨u, v, he, ht'⟩ := C.ticket_mem ht
  refine ⟨t.child, ?_, ?_⟩
  · rw [he]; exact List.mem_append_right _ List.mem_cons_self
  · rw [ht']; rfl

theorem parent_exists {i : ℕ} {l : List (CopyId V)} {x : CopyId V} (hx : x ∈ l) :
    ∃ a ∈ C.parents i l, a.node = C.parent i x.node := by
  rw [← C.tickets_children i [] l, List.mem_map] at hx
  obtain ⟨t, ht, rfl⟩ := hx
  obtain ⟨u,v,hl,he⟩ := C.ticket_mem ht
  have h := congrArg (fun t : Ticket V => t.above.node) he
  exact ⟨t.above, C.above_mem_parents ht, h⟩

theorem parents_serial_lt {i : ℕ} {l : List (CopyId V)} {a : CopyId V} (ha : a ∈ C.parents i l)
    (hQ : 0 < C.overflow) (hU : ∀ x ∈ l, C.bin i x.node < C.preferred) :
    a.serial < localCopies (C.bin i) C.overflow (C.childHistory i a.node l) := by
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ((firstCopies_mem ..).mp ha).1
  obtain ⟨u, v, he, ht'⟩ := C.ticket_mem ht
  have hx : t.child ∈ l := he.symm ▸ List.mem_append_right u List.mem_cons_self
  let x := t.child
  let p := C.parent i x.node
  have hp : t.above.node = p := congrArg (fun t => t.above.node) ht'
  have hs : t.above.serial = (localSlot (C.bin i) C.preferred C.overflow (C.childHistory i p u) x.node).1 := by
    have h := congrArg (fun t => t.above.serial) ht'
    change t.above.serial = (localSlot (C.bin i) C.preferred C.overflow
      (C.childHistory i p ([] ++ u)) x.node).1 at h
    rwa [List.nil_append] at h
  have h := (localSlot_in_bounds _ hQ (hU x hx) (C.childHistory i p u)).1
  have hpre : C.childHistory i p l = (C.childHistory i p u ++ [x.node]) ++ C.childHistory i p v := by
    rw [he, childHistory_append, childHistory]
    simp [p, x, childHistory, List.append_assoc]
  rw [hp, hpre, hs]
  exact h.trans_le (localCopies_mono_append ..)

def layer (i : ℕ) : ℕ → List (CopyId V) → List (CopyId V)
  | 0, l => l
  | d + 1, l => C.parents (i + d) (layer i d l)

theorem layer_nodup (i d : ℕ) {l : List (CopyId V)} (hl : l.Nodup) : (C.layer i d l).Nodup := by
  cases d with
  | zero => exact hl
  | succ d => exact firstCopies_nodup _ _

omit [DecidableEq V] in
theorem climb_succ_last (i d : ℕ) (v : V) :
    C.climb i (d + 1) v = C.parent (i + d) (C.climb i d v) := by
  induction d generalizing i v with
  | zero => simp [climb]
  | succ d ih =>
    change C.climb (i + 1) (d + 1) (C.parent i v) =
      C.parent (i + (d + 1)) (C.climb (i + 1) d (C.parent i v))
    rw [ih, show i + 1 + d = i + (d + 1) by omega]

theorem layer_climb_origin (i d : ℕ) (l : List (CopyId V)) {a : CopyId V} (ha : a ∈ C.layer i d l) :
    ∃ x ∈ l, a.node = C.climb i d x.node := by
  induction d generalizing a with
  | zero => exact ⟨a,ha,rfl⟩
  | succ d ih =>
    obtain ⟨x, hx, he⟩ := C.parents_origin ha
    obtain ⟨y, hy, hx'⟩ := ih hx
    exact ⟨y,hy,by rw [climb_succ_last,he,hx']⟩

theorem layer_climb_occurs (i d : ℕ) (l : List (CopyId V)) {a : CopyId V} (ha : a ∈ l) :
    ∃ x ∈ C.layer i d l, x.node = C.climb i d a.node := by
  induction d with
  | zero => exact ⟨a,ha,rfl⟩
  | succ d ih =>
    obtain ⟨x,hx,he⟩ := ih
    obtain ⟨y,hy,hx'⟩ := C.parent_exists hx
    exact ⟨y,hy,by rw [climb_succ_last,hx',he]⟩

theorem layer_split (i d : ℕ) (l : List (CopyId V)) :
    C.layer i (d + 1) l = C.layer (i + 1) d (C.parents i l) := by
  induction d with
  | zero => simp [layer]
  | succ d ih =>
    change C.parents (i + (d + 1)) (C.layer i (d + 1) l) =
      C.parents (i + 1 + d) (C.layer (i + 1) d (C.parents i l))
    rw [ih, show i + (d + 1) = i + 1 + d by omega]

theorem cells_present (i d : ℕ) (l : List (CopyId V)) :
    ∀ x ∈ C.cells i d l, x.2.isSome := by
  induction d generalizing i l with
  | zero =>
    intro x hx
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
    exact rfl
  | succ d ih =>
    intro x hx
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
    let ps := C.parents i l
    let above := C.cells (i + 1) d ps
    have hm := C.above_mem_parents ht
    change t.above ∈ ps at hm
    rw [← C.cells_keys (i + 1) d ps, List.mem_map] at hm
    obtain ⟨a, ha, he⟩ := hm
    have hf : (above.find? fun q => q.1 = t.above).isSome = true :=
      List.find?_isSome.mpr ⟨a, ha, by simp [he]⟩
    cases hfind : above.find? (fun q => q.1 = t.above) with
    | none => simp [hfind] at hf
    | some b =>
      have hsome := ih (i + 1) ps b (List.mem_of_find?_eq_some hfind)
      cases hb : b.2 <;> simp [hb] at hsome ⊢

private theorem pairwise_ne_of_mem {α β : Type*} {l : List α} {f : α → β}
    (h : l.Pairwise fun x y => f x ≠ f y) :
    ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y := by
  induction l with
  | nil => simp
  | cons a r ih =>
    obtain ⟨ha, hr⟩ := List.pairwise_cons.mp h
    intro x hx y hy he
    rcases List.mem_cons.mp hx with rfl | hx
    · rcases List.mem_cons.mp hy with rfl | hy
      · rfl
      · exact (ha _ hy he).elim
    · rcases List.mem_cons.mp hy with hy | hy
      · rw [hy] at he
        exact (ha _ hx he.symm).elim
      · exact ih hr _ hx _ hy he

theorem cells_injective (i d : ℕ) (l : List (CopyId V)) (hQ : 0 < C.overflow)
    (hbin : ∀ i v, C.bin i v < C.preferred)
    (root : V) (hroot : ∀ x ∈ l, C.climb i d x.node = root) :
    ∀ x ∈ C.cells i d l, ∀ y ∈ C.cells i d l, x.2 = y.2 → x.1 = y.1 := by
  induction d generalizing i l with
  | zero =>
    intro x hx y hy he
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hy
    have hab := Option.some.inj he
    have he := (hroot a ha).trans (hroot b hb).symm
    cases a; cases b
    congr
  | succ d ih =>
    intro x hx y hy he
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hy
    let ps := C.parents i l
    let above := C.cells (i + 1) d ps
    have hparent (z : CopyId V) (hz : z ∈ ps) : C.climb (i + 1) d z.node = root := by
      obtain ⟨a, ha, ha'⟩ := C.parents_origin hz
      rw [ha']
      exact hroot a ha
    have hot (t : Ticket V) (h : t ∈ C.tickets i [] l) :
        ∃ v ∈ above, ∃ n, above.find? (fun p => p.1 = t.above) = some v ∧
          v.1 = t.above ∧ v.2 = some n := by
      have hmem := C.above_mem_parents h
      change t.above ∈ ps at hmem
      rw [← C.cells_keys (i + 1) d ps, List.mem_map] at hmem
      obtain ⟨v,hv,he⟩ := hmem
      have hfind : (above.find? (fun p => p.1 = t.above)).isSome = true :=
        List.find?_isSome.mpr ⟨v,hv,by simp [he]⟩
      cases he : above.find? (fun p => p.1 = t.above) with
      | none => simp [he] at hfind
      | some v' =>
        have hv' := List.mem_of_find?_eq_some he
        have hsome := C.cells_present (i + 1) d ps v' hv'
        obtain ⟨v'', he'⟩ := Option.isSome_iff_exists.mp hsome
        exact ⟨v',hv',v'',rfl,by simpa using List.find?_some he, he'⟩
    obtain ⟨a, ha, m, ht₀, ht₁, ht₂⟩ := hot t ht
    obtain ⟨b, hb, n, hu₀, hu₁, hu₂⟩ := hot u hu
    change ((above.find? (fun p => p.1 = t.above)).bind Prod.snd).map _ =
      ((above.find? (fun p => p.1 = u.above)).bind Prod.snd).map _ at he
    rw [ht₀, hu₀] at he
    simp only [Option.bind_some, ht₂, hu₂, Option.map_some, Option.some.injEq] at he
    have hrad : 0 < C.radix := by unfold radix; omega
    have ht' := C.ticket_slot_lt ht hQ (fun q _ => hbin i q.node)
    have hu' := C.ticket_slot_lt hu hQ (fun q _ => hbin i q.node)
    have hserial := congrArg (· / C.radix) he
    have hslot := congrArg (· % C.radix) he
    simp only [Nat.mul_comm m, Nat.mul_comm n, Nat.mul_add_div hrad, Nat.mul_add_mod,
      Nat.div_eq_of_lt ht', Nat.div_eq_of_lt hu', Nat.add_zero, Nat.mod_eq_of_lt ht', Nat.mod_eq_of_lt hu'] at hserial hslot
    have hab := ih (i + 1) ps hparent a ha b hb (ht₂.trans ((congrArg some hserial).trans hu₂.symm))
    have htu := pairwise_ne_of_mem (C.tickets_pairwise i [] l (fun q _ => hbin i q.node)) _ ht _ hu
      (Prod.ext (ht₁.symm.trans (hab.trans hu₁)) hslot)
    exact congrArg Ticket.child htu

theorem cells_fit (i d K : ℕ) (l : List (CopyId V)) (hQ : 0 < C.overflow)
    (hbin : ∀ i v, C.bin i v < C.preferred)
    (htop : ∀ a ∈ C.layer i d l, a.serial < K) {x : CopyId V} {n : ℕ}
    (hx : (x, some n) ∈ C.cells i d l) :
    n < K * C.radix ^ d := by
  induction d generalizing i l x n with
  | zero =>
    obtain ⟨a, ha, he⟩ := List.mem_map.mp hx
    have hn := Option.some.inj (congrArg Prod.snd he)
    simpa [← hn] using htop a ha
  | succ d ih =>
    obtain ⟨t, ht, he⟩ := List.mem_map.mp hx
    let ps := C.parents i l
    let above := C.cells (i + 1) d ps
    have ht' := C.ticket_slot_lt ht hQ (fun q _ => hbin i q.node)
    have ha := congrArg Prod.snd he
    change ((above.find? fun q => q.1 = t.above).bind Prod.snd).map _ = some n at ha
    cases hfind : above.find? (fun q => q.1 = t.above) with
    | none => simp [hfind] at ha
    | some a =>
      have hm := List.mem_of_find?_eq_some hfind
      cases hb : a.2 with
      | none => simp [hfind,hb] at ha
      | some m =>
        simp only [hfind, Option.bind_some, hb, Option.map_some, Option.some.injEq] at ha
        have htop' : ∀ b ∈ C.layer (i + 1) d ps, b.serial < K := by
          rwa [C.layer_split] at htop
        have h := ih (i + 1) ps htop' (show (a.1,some m) ∈ above by rw [← hb]; exact hm)
        rw [← ha, pow_succ, ← Nat.mul_assoc]
        calc
          _ < m * C.radix + C.radix := Nat.add_lt_add_left ht' _
          _ = (m + 1) * C.radix := by ring
          _ ≤ _ := Nat.mul_le_mul_right _ h

end Routing

end DeterministicInsertion.Extension
