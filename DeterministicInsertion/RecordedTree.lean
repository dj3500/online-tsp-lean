module

public import DeterministicInsertion.LevelTree

/-! The level tree of a run, in any isometric view of its labels. -/

@[expose] public section

open scoped Classical

namespace DeterministicInsertion

variable {α β : Type*} [MetricSpace α] [PseudoMetricSpace β]

noncomputable def State.records (s : State α) : Finset (Entry α) :=
  s.entries.toFinset

omit [MetricSpace α] in
theorem State.mem_records {s : State α} {p : Entry α} : p ∈ s.records ↔ p ∈ s.entries :=
  List.mem_toFinset

abbrev State.Node (s : State α) := ↥s.records

def State.rootNode (s : State α) : s.Node := ⟨Entry.root s.first, State.mem_records.mpr s.root_mem⟩

structure State.BirthRecord (s : State α) (p : s.Node) where
  older : s.Node
  exp : ℤ
  record : p.val = older.val.child p.val.point p.val.age exp
  birth : p.val.birth = (exp : WithTop ℤ)
  age : older.val.age < p.val.age
  parentAt : older.val.At (exp + 1)
  lo : scale exp < dist older.val.point p.val.point
  hi : dist older.val.point p.val.point ≤ scale (exp + 1)
  priority : ∀ u : s.Node, u.val.age < older.val.age → u.val.At (exp + 1) →
    scale (exp + 1) < dist u.val.point p.val.point

theorem Runs.birthRecord {xs : List α} {s : State α} (h : Runs xs s)
    {p : s.Node} (hp : p ≠ s.rootNode) : Nonempty (s.BirthRecord p) := by
  rcases h.hierarchy.2.2 p.val (State.mem_records.mp p.2) with he |
    ⟨a, ha, j, hrecord, hbirth, hage, hat, hlo, hhi, hold⟩
  · exact (hp (Subtype.ext he)).elim
  · refine ⟨⟨⟨a, State.mem_records.mpr ha⟩, j - 1, hrecord, hbirth, hage, ?_, hlo, ?_, ?_⟩⟩
    · simpa only [sub_add_cancel] using hat
    · simpa only [sub_add_cancel] using hhi
    · intro u hu hj
      simpa only [sub_add_cancel] using
        hold u.val (State.mem_records.mp u.2) hu (by simpa only [sub_add_cancel] using hj)

noncomputable def Runs.recordParent {xs : List α} {s : State α} (h : Runs xs s) (p : s.Node) : s.Node :=
  if hn : p ≠ s.rootNode then (Classical.choice (h.birthRecord hn)).older else s.rootNode

noncomputable def State.birthLevel (s : State α) (p : s.Node) : ℤ := p.val.birth.untopD 0

theorem Runs.birthLevel_eq {xs : List α} {s : State α} (h : Runs xs s) {p : s.Node}
    (hp : p ≠ s.rootNode) : p.val.birth = (s.birthLevel p : WithTop ℤ) := by
  obtain ⟨C⟩ := h.birthRecord hp
  simp [State.birthLevel, C.birth]

theorem Runs.record_at {xs : List α} {s : State α} (h : Runs xs s) (p : s.Node) (j : ℤ) :
    p.val.At j ↔ p = s.rootNode ∨ j ≤ s.birthLevel p := by
  by_cases hp : p = s.rootNode
  · subst p
    simp [State.rootNode, Entry.At, Entry.root]
  · simp [Entry.At, hp, h.birthLevel_eq hp]

theorem Runs.record_edge {xs : List α} {s : State α} (h : Runs xs s) {p : s.Node}
    (hp : p ≠ s.rootNode) :
    let a := h.recordParent p
    let j := s.birthLevel p
    p.val = a.val.child p.val.point p.val.age j ∧
      a.val.age < p.val.age ∧ a.val.At (j + 1) ∧
      scale j < dist a.val.point p.val.point ∧ dist a.val.point p.val.point ≤ scale (j + 1) ∧
      (∀ u : s.Node, u.val.age < a.val.age → u.val.At (j + 1) → scale (j + 1) < dist u.val.point p.val.point) := by
  let C := Classical.choice (h.birthRecord hp)
  have hl : s.birthLevel p = C.exp := by simp [State.birthLevel, C.birth]
  have ha : h.recordParent p = C.older := by rw [Runs.recordParent, dite_eq_left hp]
  simpa only [ha, hl] using ⟨C.record, C.age, C.parentAt, C.lo, C.hi, C.priority⟩

noncomputable def Runs.levelTree {xs : List α} {s : State α} (h : Runs xs s)
    (view : s.Node → β) (hd : ∀ p q, dist (view p) (view q) = dist p.val.point q.val.point) :
    LevelTree s.Node β where
  root := s.rootNode
  point := view
  birth := s.birthLevel
  parent := h.recordParent
  age := fun p => p.val.age
  right := fun p => p.val.right
  address := fun p => p.val.address
  age_inj := fun p q he => Subtype.ext (h.ages_distinct _ (State.mem_records.mp p.2) _
    (State.mem_records.mp q.2) he)
  address_inj := fun p q he => Subtype.ext (h.key_injective (State.mem_records.mp p.2)
    (State.mem_records.mp q.2) (congrArg (· ++ [terminalToken]) he))
  edge := by
    intro p hp
    dsimp only
    obtain ⟨he, hage, hat, hlo, hhi, _⟩ := h.record_edge hp
    rw [hd]
    have ha := congrArg Entry.address he
    change p.val.address = (h.recordParent p).val.address ++
      branchKey ((h.recordParent p).val.child p.val.point p.val.age (s.birthLevel p)).right
        (s.birthLevel p) p.val.age at ha
    rw [← congrArg Entry.right he] at ha
    exact ⟨hage, (h.record_at _ _).mp hat, hlo, hhi, ha⟩
  priority := by
    intro p hp u hu hat
    rw [hd]
    exact (h.record_edge hp).2.2.2.2.2 u hu ((h.record_at _ _).mpr hat)
  sign := by
    intro p hp
    let a := h.recordParent p
    have he := (h.record_edge hp).1
    have hright := congrArg Entry.right he
    change p.val.right = (a.val.child p.val.point p.val.age (s.birthLevel p)).right at hright
    by_cases ha : a = s.rootNode
    · rw [ite_eq_left ha]
      rw [ha] at hright
      exact hright
    · have hpar : a.val.parent = some ((h.recordParent a).val.point, (h.recordParent a).val.age) :=
        congrArg Entry.parent (h.record_edge ha).1
      rw [ite_eq_right ha]
      simp only [hd]
      simpa only [Entry.child, hpar] using hright
  separated := by
    intro j p q hne hp hq
    rw [hd]
    exact h.hierarchy.1 _ (State.mem_records.mp p.2) _ (State.mem_records.mp q.2)
      (fun he => hne (Subtype.ext he)) _ ((h.record_at _ _).mpr hp) ((h.record_at _ _).mpr hq)
  tokens := fun j p hp t ht =>
    h.address_level (State.mem_records.mp p.2) ((h.record_at _ _).mpr hp) ht

end DeterministicInsertion
