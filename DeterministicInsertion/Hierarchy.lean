module

public import DeterministicInsertion.Algorithm

/-!
# Levels of the recorded tree

The keys are ordered lexicographically. At a coarsening step the new branches
are inserted in the interval around their parent's terminal token: all previously
present branches are outside that interval. Thus taking ancestors preserves the
order of the blocks, without having to reconstruct each level word.
-/

@[expose] public section

namespace DeterministicInsertion

variable {α : Type*} [MetricSpace α]

def State.AgesDistinct (s : State α) : Prop :=
  ∀ p ∈ s.entries, ∀ q ∈ s.entries, p.age = q.age → p = q

theorem Runs.ages_distinct {xs : List α} {s : State α} (h : Runs xs s) : s.AgesDistinct := by
  induction h with
  | first x =>
    intro p hp q hq _
    exact (List.mem_singleton.mp hp).trans (List.mem_singleton.mp hq).symm
  | @next xs s x hs hx ih =>
    intro p hp q hq he
    rcases (State.mem_insert hx).mp hp with rfl | hp <;> rcases (State.mem_insert hx).mp hq with rfl | hq
    · rfl
    · have hlt := hs.hierarchy.2.1 q hq
      change s.entries.length = q.age at he
      omega
    · have hlt := hs.hierarchy.2.1 p hp
      change p.age = s.entries.length at he
      omega
    · exact ih p hp q hq he

def tokenAge (t : OrderToken) : ℕ := (ofLex (ofLex t).2).2

@[simp] theorem tokenAge_branch (b : Bool) (j : ℤ) (i : ℕ) :
    tokenAge (branchToken b j i) = i := by cases b <;> rfl

theorem Runs.address_age {xs : List α} {s : State α} (h : Runs xs s)
    {p : Entry α} (hp : p ∈ s.entries) : tokenAge (p.address.reverse.headD terminalToken) = p.age := by
  rcases h.hierarchy.2.2 p hp with rfl | ⟨a, _, j, he, _⟩
  · rfl
  · have hadd :
        p.address = a.address ++ branchKey (a.child p.point p.age (j - 1)).right (j - 1) p.age :=
      congrArg Entry.address he
    rw [hadd, List.reverse_append]
    exact tokenAge_branch _ _ _

theorem Runs.key_injective {xs : List α} {s : State α} (h : Runs xs s)
    {p q : Entry α} (hp : p ∈ s.entries) (hq : q ∈ s.entries) (he : p.key = q.key) : p = q := by
  have ha : p.address = q.address := List.append_cancel_right he
  exact h.ages_distinct p hp q hq ((h.address_age hp).symm.trans (ha ▸ h.address_age hq))

omit [MetricSpace α] in
private theorem pairwise_insert_before {l : List (Entry α)} (h : l.Pairwise Entry.before) {x : Entry α}
    (hne : ∀ p ∈ l, x.key ≠ p.key) : (l.orderedInsert Entry.before x).Pairwise Entry.before := by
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

theorem Runs.ordered {xs : List α} {s : State α} (h : Runs xs s) : s.entries.Pairwise Entry.before := by
  induction h with
  | first x => simp [State.initial]
  | @next xs s x hs hx ih =>
    refine pairwise_insert_before ih fun p hp he => ?_
    have he' := (hs.next hx).key_injective (State.mem_insert hx |>.mpr (Or.inl rfl))
      (State.mem_insert hx |>.mpr (Or.inr hp)) he
    exact hx p hp (congrArg Entry.point he')

theorem Runs.address_level {xs : List α} {s : State α} (h : Runs xs s)
    {p : Entry α} (hp : p ∈ s.entries) {j : ℤ} (hj : p.At j) {t : OrderToken} (ht : t ∈ p.address) :
    ∃ b k i, j ≤ k ∧ t = branchToken b k i := by
  induction h generalizing p j with
  | first x =>
    rw [List.mem_singleton.mp hp] at ht
    exact (List.not_mem_nil ht).elim
  | @next xs s x hs hx ih =>
    rcases (State.mem_insert hx).mp hp with rfl | hp
    · let c := s.select x hx
      change (j : WithTop ℤ) ≤ ((c.level - 1 : ℤ) : WithTop ℤ) at hj
      have hle := WithTop.coe_le_coe.mp hj
      change t ∈ c.center.address ++ branchKey (s.newEntry x hx).right (c.level - 1) s.entries.length at ht
      rcases List.mem_append.mp ht with ht | ht
      · have hc := s.select_spec x hx
        exact ih hc.1 ((WithTop.coe_le_coe.mpr (by omega : j ≤ c.level)).trans hc.2.1) ht
      · exact ⟨_, _, _, hle, List.mem_singleton.mp ht⟩
    · exact ih hp hj ht

def NearToken (j : ℤ) (d : OrderToken) : Prop :=
  d = terminalToken ∨ ∃ b i, d = branchToken b j i

def OldToken (j : ℤ) (d : OrderToken) : Prop :=
  ∃ b k i, j < k ∧ d = branchToken b k i

theorem old_token_gap {j : ℤ} {d : OrderToken} (h : OldToken j d) :
    (∀ t, NearToken j t → d < t) ∨ (∀ t, NearToken j t → t < d) := by
  obtain ⟨b, k, i, hk, rfl⟩ := h
  cases b with
  | false =>
    left
    rintro t (rfl | ⟨b', i', rfl⟩)
    · simp [branchToken, terminalToken, orderToken_lt]
    · cases b' <;> simp [branchToken, orderToken_lt, hk]
  | true =>
    right
    rintro t (rfl | ⟨b', i', rfl⟩)
    · simp [branchToken, terminalToken, orderToken_lt]
    · cases b' <;> simp [branchToken, orderToken_lt, hk]

private theorem lex_head_le {a b : OrderToken} {l r : List OrderToken} (h : a :: l < b :: r) : a ≤ b := by
  change List.Lex (· < ·) _ _ at h
  cases h with
  | rel he => exact he.le
  | cons => exact le_rfl

theorem compare_through_level {j : ℤ} {p q : List OrderToken}
    (hp : ∀ t ∈ p, OldToken j t) (hq : ∀ t ∈ q, OldToken j t) (h : p ++ [terminalToken] < q ++ [terminalToken])
    {a b : OrderToken} (ha : NearToken j a) (hb : NearToken j b) (u v : List OrderToken) :
    p ++ a :: u < q ++ b :: v := by
  induction p generalizing q with
  | nil =>
    cases q with
    | nil => exact (lt_irrefl _ h).elim
    | cons t q =>
      have ht := lex_head_le h
      rcases old_token_gap (hq t (by simp)) with hl | hr
      · exact (not_lt_of_ge ht) (hl _ (Or.inl rfl)) |>.elim
      · exact List.Lex.rel (hr _ ha)
  | cons t p ih =>
    cases q with
    | nil =>
      have ht := lex_head_le h
      rcases old_token_gap (hp t (by simp)) with hl | hr
      · exact List.Lex.rel (hl _ hb)
      · exact (not_lt_of_ge ht) (hr _ (Or.inl rfl)) |>.elim
    | cons z q =>
      rcases lt_trichotomy t z with htz | rfl | hzt
      · exact List.Lex.rel htz
      · have hh := List.lex_cons_iff.mp h
        exact List.Lex.cons (ih (fun t ht => hp t (List.mem_cons_of_mem _ ht))
          (fun t ht => hq t (List.mem_cons_of_mem _ ht)) hh)
      · exact (not_lt_of_ge (lex_head_le h)) hzt |>.elim

end DeterministicInsertion
