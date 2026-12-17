module

public import DeterministicInsertion.SideTree
public import DeterministicInsertion.RecordedTree

/-!
# The modified algorithm of Remark `rem:line`

Remark `rem:line` modifies Step 2 of the algorithm for the children of the root: with `x₂` the
second request, a new child `x` of the root `ρ` gets the side `Right` if and only if
`d(x₂, x) < max {d(ρ, x₂), d(ρ, x)}`. Everything else is unchanged: Step 1 (`State.select`), the
side rule for the other nodes, and the tour order (the order of the keys).

We define the modified algorithm with an arbitrary *reference point* `z` in place of `x₂`
(`Entry.childMod`, `State.insertMod`, `RunsModWith z`), and the algorithm of the remark as the
case where `z` is the second request (`RunsMod`). The algorithm stays online: when the second
request arrives, it is the new request itself (and the rule places it on the right of the
root), and afterwards it is known.

The invariants of the algorithm (Lemma `lem:invariants`, `Runs.hierarchy`, `Runs.ordered`, ...)
hold for the modification with the same proofs, which are repeated here, and the tree of a run
is a `SideTree` (`RunsModWith.sideTree`) whose children of the root obey the modified rule
(`RunsModWith.sideTree_right_of_root`). (The priority rule holds as well, since Step 1 is
unchanged, but it is not needed and not recorded here.)
-/

@[expose] public section

open scoped Classical

namespace DeterministicInsertion

variable {α : Type*} [MetricSpace α]

/-- The new entry for a request `x` with parent `p` in the modified algorithm with reference
point `z`. It is `Entry.child` except for the side of a child of the root (the entry `p` with
`p.parent = none`): then `x` is placed on the right of the root `ρ = p.point` if and only if
`d(z, x) < max {d(ρ, z), d(ρ, x)}`. -/
noncomputable def Entry.childMod (z : α) (p : Entry α) (x : α) (age : ℕ) (j : ℤ) : Entry α := by
  classical
  let right := match p.parent with
    | none => decide (dist z x < max (dist p.point z) (dist p.point x))
    | some (a, _) => if dist a p.point ≤ dist a x then p.right else !p.right
  exact ⟨x, age, j, some (p.point, p.age), right, p.address ++ branchKey right j age⟩

/-- The modification only concerns the children of the root: for a parent `p` that is not the
root (`p.parent ≠ none`), `Entry.childMod` is `Entry.child`. -/
theorem Entry.childMod_of_parent (z : α) {p : Entry α} (x : α) (age : ℕ) (j : ℤ) {a : α × ℕ}
    (hp : p.parent = some a) : p.childMod z x age j = p.child x age j := by
  simp [Entry.childMod, Entry.child, hp]

/-- The entry of a new request in the modified algorithm: Step 1 as in `State.newEntry`, Step 2
by `Entry.childMod`. -/
noncomputable def State.newEntryMod (z : α) (s : State α) (x : α) (hx : s.Fresh x) : Entry α :=
  let c := s.select x hx
  c.center.childMod z x s.entries.length (c.level - 1)

/-- Inserting a new request in the modified algorithm (Step 3: by its key, as in
`State.insert`). -/
noncomputable def State.insertMod (z : α) (s : State α) (x : α) (hx : s.Fresh x) : State α :=
  ⟨s.first, s.entries.orderedInsert Entry.before (s.newEntryMod z x hx),
    by simpa only [List.mem_orderedInsert] using
      (Or.inr s.root_mem : Entry.root s.first = s.newEntryMod z x hx ∨ _)⟩

/-- The modified algorithm inserts every new request into one gap of the tour, without changing
the relative order of the earlier requests (Lemma `lem:legal`), like `State.insert_legal`. -/
theorem State.insertMod_legal (z : α) (s : State α) (x : α) (hx : s.Fresh x) :
    ∃ l r, s.tour = l ++ r ∧ (s.insertMod z x hx).tour = l ++ x :: r := by
  let e := s.newEntryMod z x hx
  let l := s.entries.takeWhile (fun p => ¬ e.before p)
  let r := s.entries.dropWhile (fun p => ¬ e.before p)
  refine ⟨l.map Entry.point, r.map Entry.point, ?_, ?_⟩
  · have h : l ++ r = s.entries := List.takeWhile_append_dropWhile
    rw [← List.map_append, h]
    rfl
  · change (s.entries.orderedInsert Entry.before e).map Entry.point = _
    rw [List.orderedInsert_eq_take_drop, List.map_append, List.map_cons]
    rfl

/-- `RunsModWith z xs s`: `s` is the state of the modified algorithm with reference point `z`
after the distinct requests `xs` (in order of arrival). -/
inductive RunsModWith (z : α) : List α → State α → Prop
  | first (x : α) : RunsModWith z [x] (State.initial x)
  | next {xs : List α} {s : State α} {x : α} :
      RunsModWith z xs s → (hx : s.Fresh x) → RunsModWith z (xs ++ [x]) (s.insertMod z x hx)

/-- `RunsMod xs s`: `s` is the state of the modified algorithm of Remark `rem:line` after the
distinct requests `xs`, whose reference point is the second request `x₂` (it is not used while
there is only one request). -/
def RunsMod (xs : List α) (s : State α) : Prop :=
  match xs with
  | [] => False
  | ρ :: rest => RunsModWith (rest.headD ρ) (ρ :: rest) s

theorem RunsMod.withSecond {ρ x₂ : α} {rest : List α} {s : State α}
    (h : RunsMod (ρ :: x₂ :: rest) s) : RunsModWith x₂ (ρ :: x₂ :: rest) s := h

section Invariants

variable {z : α}

theorem State.mem_insertMod {s : State α} {x : α} (hx : s.Fresh x) {p : Entry α} :
    p ∈ (s.insertMod z x hx).entries ↔ p = s.newEntryMod z x hx ∨ p ∈ s.entries :=
  List.mem_orderedInsert Entry.before

@[simp] theorem State.insertMod_length (s : State α) (x : α) (hx : s.Fresh x) :
    (s.insertMod z x hx).entries.length = s.entries.length + 1 :=
  List.orderedInsert_length Entry.before _ _

theorem State.insertMod_perm (s : State α) (x : α) (hx : s.Fresh x) :
    List.Perm (s.insertMod z x hx).tour (x :: s.tour) :=
  (List.perm_orderedInsert Entry.before _ _).map Entry.point

theorem State.insertMod_separated {s : State α} (hs : s.Separated) (x : α) (hx : s.Fresh x) :
    (s.insertMod z x hx).Separated := by
  intro p hp q hq hn j hj hk
  simp only [insertMod, List.mem_orderedInsert] at hp hq
  rcases hp with rfl | hp <;> rcases hq with rfl | hq
  · exact (hn rfl).elim
  · rw [dist_comm]
    exact s.newEntry_separated hx hq hk hj
  · exact s.newEntry_separated hx hp hj hk
  · exact hs p hp q hq hn j hj hk

theorem State.insertMod_agesBounded {s : State α} (hs : s.AgesBounded) (x : α)
    (hx : s.Fresh x) : (s.insertMod z x hx).AgesBounded := by
  intro p hp
  rw [s.insertMod_length x hx]
  rcases (State.mem_insertMod hx).mp hp with rfl | hp
  · exact Nat.lt_succ_self _
  · exact Nat.lt_succ_of_lt (hs p hp)

/-- The modified version of `State.ParentInvariant` (Lemma `lem:invariants`(b)), without the
priority rule. -/
def State.ParentInvariantMod (z : α) (s : State α) : Prop :=
  ∀ p ∈ s.entries, p = Entry.root s.first ∨
    ∃ a ∈ s.entries, ∃ j : ℤ,
      p = a.childMod z p.point p.age (j - 1) ∧ p.birth = (j - 1 : ℤ) ∧
      a.age < p.age ∧ a.At j ∧
      scale (j - 1) < dist a.point p.point ∧ dist a.point p.point ≤ scale j

theorem State.insertMod_parentInvariant {s : State α} (hs : s.AgesBounded)
    (ht : s.ParentInvariantMod z) (x : α) (hx : s.Fresh x) :
    (s.insertMod z x hx).ParentInvariantMod z := by
  intro p hp
  rcases (State.mem_insertMod hx).mp hp with rfl | hp
  · right
    obtain ⟨ha, hat, hl, hh, _⟩ := s.select_spec x hx
    exact ⟨(s.select x hx).center, (State.mem_insertMod hx).mpr (Or.inr ha),
      (s.select x hx).level, rfl, rfl, hs _ ha, hat, hl, hh⟩
  · rcases ht p hp with h | ⟨a, ha, j, hrec, hbirth, hage, hat, hlo, hhi⟩
    · exact Or.inl h
    · exact Or.inr ⟨a, (State.mem_insertMod hx).mpr (Or.inr ha), j, hrec, hbirth, hage, hat,
        hlo, hhi⟩

variable {xs : List α} {s : State α}

/-- Lemma `lem:invariants`(a) and (b) for the modified algorithm. -/
theorem RunsModWith.invariants (h : RunsModWith z xs s) :
    s.Separated ∧ s.AgesBounded ∧ s.ParentInvariantMod z := by
  induction h with
  | first x => exact ⟨State.initial_separated x, State.initial_agesBounded x,
      fun p hp => Or.inl (List.mem_singleton.mp hp)⟩
  | next _ hx ih =>
    exact ⟨State.insertMod_separated ih.1 _ hx, State.insertMod_agesBounded ih.2.1 _ hx,
      State.insertMod_parentInvariant ih.2.1 ih.2.2 _ hx⟩

theorem RunsModWith.perm (h : RunsModWith z xs s) : List.Perm s.tour xs := by
  induction h with
  | first => rfl
  | next _ hx ih =>
    exact (State.insertMod_perm _ _ hx).trans
      ((ih.cons _).trans (List.perm_append_singleton _ _).symm)

theorem RunsModWith.nodup (h : RunsModWith z xs s) : xs.Nodup := by
  induction h with
  | first => simp
  | @next xs s x h hx ih =>
    refine List.nodup_append.mpr ⟨ih, by simp, ?_⟩
    intro p hp a ha
    rw [List.mem_singleton.mp ha]
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (h.perm.mem_iff.mpr hp)
    exact (hx q hq).symm

/-- The root of the state is the first request. -/
theorem RunsModWith.head (h : RunsModWith z xs s) : xs.head? = some s.first := by
  induction h with
  | first => rfl
  | next _ _ ih =>
    rw [List.head?_append, ih]
    rfl

theorem RunsModWith.ages_distinct (h : RunsModWith z xs s) : s.AgesDistinct := by
  induction h with
  | first x =>
    intro p hp q hq _
    exact (List.mem_singleton.mp hp).trans (List.mem_singleton.mp hq).symm
  | @next xs s x hs hx ih =>
    intro p hp q hq he
    rcases (State.mem_insertMod hx).mp hp with rfl | hp <;>
      rcases (State.mem_insertMod hx).mp hq with rfl | hq
    · rfl
    · have hlt := hs.invariants.2.1 q hq
      change s.entries.length = q.age at he
      omega
    · have hlt := hs.invariants.2.1 p hp
      change p.age = s.entries.length at he
      omega
    · exact ih p hp q hq he

theorem RunsModWith.address_age (h : RunsModWith z xs s) {p : Entry α} (hp : p ∈ s.entries) :
    tokenAge (p.address.reverse.headD terminalToken) = p.age := by
  rcases h.invariants.2.2 p hp with rfl | ⟨a, _, j, he, _⟩
  · rfl
  · have hadd : p.address =
        a.address ++ branchKey (a.childMod z p.point p.age (j - 1)).right (j - 1) p.age :=
      congrArg Entry.address he
    rw [hadd, List.reverse_append]
    exact tokenAge_branch _ _ _

theorem RunsModWith.key_injective (h : RunsModWith z xs s) {p q : Entry α}
    (hp : p ∈ s.entries) (hq : q ∈ s.entries) (he : p.key = q.key) : p = q := by
  have ha : p.address = q.address := List.append_cancel_right he
  exact h.ages_distinct p hp q hq ((h.address_age hp).symm.trans (ha ▸ h.address_age hq))

omit [MetricSpace α] in
private theorem pairwise_insert_before' {l : List (Entry α)} (h : l.Pairwise Entry.before)
    {x : Entry α} (hne : ∀ p ∈ l, x.key ≠ p.key) :
    (l.orderedInsert Entry.before x).Pairwise Entry.before := by
  induction l with
  | nil => simp
  | cons p l ih =>
    obtain ⟨hp, hl⟩ := List.pairwise_cons.mp h
    rw [List.orderedInsert_cons]
    by_cases hlt : x.before p
    · rw [ite_eq_left hlt]
      exact List.pairwise_cons.mpr ⟨fun y hy => by
        rcases List.mem_cons.mp hy with rfl | hy
        · exact hlt
        · exact lt_trans hlt (hp _ hy), h⟩
    · rw [ite_eq_right hlt]
      exact List.pairwise_cons.mpr ⟨fun y hy => by
        rcases (List.mem_orderedInsert Entry.before).mp hy with rfl | hy
        · exact lt_of_le_of_ne (le_of_not_gt hlt) (hne p (by simp)).symm
        · exact hp y hy, ih hl (fun q hq => hne q (List.mem_cons_of_mem _ hq))⟩

/-- The entries are listed in tour order, that is, in the order of their keys. -/
theorem RunsModWith.ordered (h : RunsModWith z xs s) : s.entries.Pairwise Entry.before := by
  induction h with
  | first x => simp [State.initial]
  | @next xs s x hs hx ih =>
    refine pairwise_insert_before' ih fun p hp he => ?_
    have he' := (hs.next hx).key_injective (State.mem_insertMod hx |>.mpr (Or.inl rfl))
      (State.mem_insertMod hx |>.mpr (Or.inr hp)) he
    exact hx p hp (congrArg Entry.point he')

theorem RunsModWith.address_level (h : RunsModWith z xs s) {p : Entry α} (hp : p ∈ s.entries)
    {j : ℤ} (hj : p.At j) {t : OrderToken} (ht : t ∈ p.address) :
    ∃ b k i, j ≤ k ∧ t = branchToken b k i := by
  induction h generalizing p j with
  | first x =>
    rw [List.mem_singleton.mp hp] at ht
    exact (List.not_mem_nil ht).elim
  | @next xs s x hs hx ih =>
    rcases (State.mem_insertMod hx).mp hp with rfl | hp
    · let c := s.select x hx
      change (j : WithTop ℤ) ≤ ((c.level - 1 : ℤ) : WithTop ℤ) at hj
      have hle := WithTop.coe_le_coe.mp hj
      change t ∈ c.center.address ++
        branchKey (s.newEntryMod z x hx).right (c.level - 1) s.entries.length at ht
      rcases List.mem_append.mp ht with ht | ht
      · have hc := s.select_spec x hx
        exact ih hc.1 ((WithTop.coe_le_coe.mpr (by omega : j ≤ c.level)).trans hc.2.1) ht
      · exact ⟨_, _, _, hle, List.mem_singleton.mp ht⟩
    · exact ih hp hj ht

end Invariants

section Tree

variable {z : α} {xs : List α} {s : State α}

/-- The data recorded at the birth of a non-root node in the modified algorithm (the analogue
of `State.BirthRecord`). -/
structure State.BirthRecordMod (z : α) (s : State α) (p : s.Node) where
  older : s.Node
  exp : ℤ
  record : p.val = older.val.childMod z p.val.point p.val.age exp
  birth : p.val.birth = (exp : WithTop ℤ)
  age : older.val.age < p.val.age
  parentAt : older.val.At (exp + 1)
  lo : scale exp < dist older.val.point p.val.point
  hi : dist older.val.point p.val.point ≤ scale (exp + 1)

theorem RunsModWith.birthRecord (h : RunsModWith z xs s) {p : s.Node} (hp : p ≠ s.rootNode) :
    Nonempty (s.BirthRecordMod z p) := by
  rcases h.invariants.2.2 p.val (State.mem_records.mp p.2) with he |
    ⟨a, ha, j, hrecord, hbirth, hage, hat, hlo, hhi⟩
  · exact (hp (Subtype.ext he)).elim
  · refine ⟨⟨⟨a, State.mem_records.mpr ha⟩, j - 1, hrecord, hbirth, hage, ?_, hlo, ?_⟩⟩
    · simpa only [sub_add_cancel] using hat
    · simpa only [sub_add_cancel] using hhi

/-- The parent of a node of a run of the modified algorithm. -/
noncomputable def RunsModWith.recordParent (h : RunsModWith z xs s) (p : s.Node) : s.Node :=
  if hn : p ≠ s.rootNode then (Classical.choice (h.birthRecord hn)).older else s.rootNode

theorem RunsModWith.birthLevel_eq (h : RunsModWith z xs s) {p : s.Node}
    (hp : p ≠ s.rootNode) : p.val.birth = (s.birthLevel p : WithTop ℤ) := by
  obtain ⟨C⟩ := h.birthRecord hp
  simp [State.birthLevel, C.birth]

theorem RunsModWith.record_at (h : RunsModWith z xs s) (p : s.Node) (j : ℤ) :
    p.val.At j ↔ p = s.rootNode ∨ j ≤ s.birthLevel p := by
  by_cases hp : p = s.rootNode
  · subst p
    simp [State.rootNode, Entry.At, Entry.root]
  · simp [Entry.At, hp, h.birthLevel_eq hp]

theorem RunsModWith.record_edge (h : RunsModWith z xs s) {p : s.Node} (hp : p ≠ s.rootNode) :
    let a := h.recordParent p
    let j := s.birthLevel p
    p.val = a.val.childMod z p.val.point p.val.age j ∧
      a.val.age < p.val.age ∧ a.val.At (j + 1) ∧
      scale j < dist a.val.point p.val.point ∧ dist a.val.point p.val.point ≤ scale (j + 1) := by
  let C := Classical.choice (h.birthRecord hp)
  have hl : s.birthLevel p = C.exp := by simp [State.birthLevel, C.birth]
  have ha : h.recordParent p = C.older := by rw [RunsModWith.recordParent, dite_eq_left hp]
  simpa only [ha, hl] using ⟨C.record, C.age, C.parentAt, C.lo, C.hi⟩

/-- The tree of a run of the modified algorithm, as a `SideTree` (the analogue of
`Runs.levelTree`). -/
noncomputable def RunsModWith.sideTree (h : RunsModWith z xs s) : SideTree s.Node α where
  root := s.rootNode
  point := fun p => p.val.point
  birth := s.birthLevel
  parent := h.recordParent
  age := fun p => p.val.age
  right := fun p => p.val.right
  address := fun p => p.val.address
  address_inj := fun p q he => Subtype.ext (h.key_injective (State.mem_records.mp p.2)
    (State.mem_records.mp q.2) (congrArg (· ++ [terminalToken]) he))
  edge := by
    intro p hp
    dsimp only
    obtain ⟨he, hage, hat, hlo, hhi⟩ := h.record_edge hp
    have ha := congrArg Entry.address he
    change p.val.address = (h.recordParent p).val.address ++
      branchKey ((h.recordParent p).val.childMod z p.val.point p.val.age (s.birthLevel p)).right
        (s.birthLevel p) p.val.age at ha
    rw [← congrArg Entry.right he] at ha
    exact ⟨hage, (h.record_at _ _).mp hat, hlo, hhi, ha⟩
  sign := by
    intro p hp ha
    have hright := congrArg Entry.right (h.record_edge hp).1
    have hpar : (h.recordParent p).val.parent = some ((h.recordParent (h.recordParent p)).val.point,
        (h.recordParent (h.recordParent p)).val.age) :=
      congrArg Entry.parent (h.record_edge ha).1
    simpa only [Entry.childMod, hpar] using hright
  separated := by
    intro j p q hne hp hq
    exact h.invariants.1 _ (State.mem_records.mp p.2) _ (State.mem_records.mp q.2)
      (fun he => hne (Subtype.ext he)) _ ((h.record_at _ _).mpr hp) ((h.record_at _ _).mpr hq)
  tokens := fun j p hp t ht =>
    h.address_level (State.mem_records.mp p.2) ((h.record_at _ _).mpr hp) ht

/-- **The modified rule at the root**: a child `p` of the root `ρ` lies on the right if and only
if `d(z, p) < max {d(ρ, z), d(ρ, p)}`. -/
theorem RunsModWith.sideTree_right_of_root (h : RunsModWith z xs s) {p : s.Node}
    (hp : p ≠ h.sideTree.root) (ha : h.sideTree.parent p = h.sideTree.root) :
    h.sideTree.right p = true ↔
      dist z (h.sideTree.point p) < max (dist s.first z) (dist s.first (h.sideTree.point p)) := by
  have hright := congrArg Entry.right (h.record_edge hp).1
  change h.recordParent p = s.rootNode at ha
  rw [ha] at hright
  change p.val.right = true ↔ dist z p.val.point < max (dist s.first z) (dist s.first p.val.point)
  rw [hright]
  simp [Entry.childMod, State.rootNode, Entry.root]

end Tree

end DeterministicInsertion
