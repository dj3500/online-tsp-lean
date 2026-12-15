module

public import DeterministicInsertion.Result

/-! Repeated arrivals extend the block of copies of their existing location. -/

@[expose] public section

namespace DeterministicInsertion

variable {α : Type*} [MetricSpace α] [DecidableEq α]

omit [DecidableEq α] in
private theorem pathFrom_triangle (a p b : α) (l : List α) :
    pathFrom a (l ++ [b]) ≤ dist a p + pathFrom p (l ++ [b]) := by
  cases l with
  | nil => simpa [pathFrom] using dist_triangle a p b
  | cons x l =>
    simp only [List.cons_append, pathFrom]
    linarith [dist_triangle a p x]

omit [DecidableEq α] in
theorem pathFrom_sublist (a b : α) {l r : List α} (h : l.Sublist r) :
    pathFrom a (l ++ [b]) ≤ pathFrom a (r ++ [b]) := by
  induction h generalizing a with
  | slnil => exact le_rfl
  | cons p _ ih =>
    exact (pathFrom_triangle a p b _).trans (add_le_add (le_refl _) (ih p))
  | cons_cons p _ ih => exact add_le_add (le_refl _) (ih p)

omit [DecidableEq α] in
theorem listCycleLength_sublist {l r : List α} (h : l.Sublist r) :
    listCycleLength l ≤ listCycleLength r := by
  cases r with
  | nil => rw [List.sublist_nil.mp h]
  | cons a r =>
    exact (listCycleLength_le_pathFrom_closed a l).trans (by
      simpa only [List.cons_append, pathFrom, dist_self, zero_add, listCycleLength] using
        pathFrom_sublist a a h)

def expand (arrivals word : List α) : List α :=
  word.flatMap fun p => List.replicate (arrivals.count p) p

omit [MetricSpace α] in
theorem expand_append (xs l r : List α) :
    expand xs (l ++ r) = expand xs l ++ expand xs r := List.flatMap_append

omit [MetricSpace α] in
theorem expand_cons (xs l : List α) (p : α) :
    expand xs (p :: l) = List.replicate (xs.count p) p ++ expand xs l := rfl

omit [DecidableEq α] in
private theorem pathFrom_copies (a : α) (r : List α) (n : ℕ) :
    pathFrom a (List.replicate n a ++ r) = pathFrom a r := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.replicate_succ, List.cons_append, pathFrom, dist_self, zero_add, ih]

private theorem pathFrom_expand_closed (arrivals : List α) (a b : α) (l : List α)
    (h : ∀ p ∈ l, p ∈ arrivals) :
    pathFrom a (expand arrivals l ++ [b]) = pathFrom a (l ++ [b]) := by
  induction l generalizing a with
  | nil => rfl
  | cons p l ih =>
    have hp : 0 < arrivals.count p := List.count_pos_iff.mpr (h p List.mem_cons_self)
    obtain ⟨n, hn⟩ : ∃ n, arrivals.count p = n + 1 := ⟨arrivals.count p - 1, by omega⟩
    simp only [expand, List.flatMap_cons, hn, List.replicate_succ, List.cons_append, List.append_assoc,
      pathFrom, pathFrom_copies]
    exact congrArg (dist a p + ·) (ih p fun x hx => h x (List.mem_cons_of_mem _ hx))

theorem listCycleLength_expand (arrivals word : List α) (h : ∀ p ∈ word, p ∈ arrivals) :
    listCycleLength (expand arrivals word) = listCycleLength word := by
  cases word with
  | nil => rfl
  | cons p l =>
    have hp : 0 < arrivals.count p := List.count_pos_iff.mpr (h p List.mem_cons_self)
    obtain ⟨n, hn⟩ : ∃ n, arrivals.count p = n + 1 := ⟨arrivals.count p - 1, by omega⟩
    simp only [expand, List.flatMap_cons, hn, List.replicate_succ, List.cons_append, listCycleLength,
      List.append_assoc, pathFrom_copies]
    exact pathFrom_expand_closed arrivals p p l (fun x hx => h x (List.mem_cons_of_mem _ hx))

omit [MetricSpace α] in
private theorem expand_unchanged (xs l : List α) (x : α) (hx : x ∉ l) :
    expand (xs ++ [x]) l = expand xs l := by
  induction l with
  | nil => rfl
  | cons y l ih =>
    have hne : x ≠ y := fun he => hx (he.symm ▸ (List.mem_cons_self : y ∈ y :: l))
    rw [expand_cons, expand_cons, ih (fun h => hx (List.mem_cons_of_mem _ h))]
    simp [List.count_append, hne]

inductive RunsWithCopies : List α → List α → State α → Prop
  | first (p : α) : RunsWithCopies [p] [p] (State.initial p)
  | duplicate {xs ds : List α} {s : State α} {p : α} :
      RunsWithCopies xs ds s → p ∈ ds → RunsWithCopies (xs ++ [p]) ds s
  | fresh {xs ds : List α} {s : State α} {p : α} :
      RunsWithCopies xs ds s → (hp : s.Fresh p) → RunsWithCopies (xs ++ [p]) (ds ++ [p]) (s.insert p hp)

omit [DecidableEq α] in
theorem RunsWithCopies.distinct {xs ds : List α} {s : State α} (h : RunsWithCopies xs ds s) : Runs ds s := by
  induction h with
  | first => exact .first _
  | duplicate _ _ ih => exact ih
  | fresh _ hp ih => exact ih.next hp

omit [DecidableEq α] in
theorem RunsWithCopies.mem_support {xs ds : List α} {s : State α} (h : RunsWithCopies xs ds s) (p : α) :
    p ∈ ds ↔ p ∈ xs := by
  induction h with
  | first => rfl
  | @duplicate xs ds s y h hy ih =>
    rw [List.mem_append, List.mem_singleton, ← ih]
    exact ⟨Or.inl, fun h => h.elim id fun he => he.symm ▸ hy⟩
  | fresh _ _ ih => simp only [List.mem_append, ih]

omit [DecidableEq α] in
theorem Runs.nodup {xs : List α} {s : State α} (h : Runs xs s) : xs.Nodup := by
  induction h with
  | first => simp
  | @next xs s x h hx ih =>
    refine List.nodup_append.mpr ⟨ih, by simp, ?_⟩
    intro p hp a ha
    rw [List.mem_singleton.mp ha]
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (h.perm.mem_iff.mpr hp)
    exact (hx q hq).symm

theorem RunsWithCopies.exists {xs : List α} (h : xs ≠ []) : ∃ ds s, RunsWithCopies xs ds s := by
  induction xs using List.reverseRecOn with
  | nil => exact (h rfl).elim
  | append_singleton ys p ih =>
    by_cases h : ys = []
    · subst ys
      exact ⟨_, _, .first p⟩
    obtain ⟨ds, s, hs⟩ := ih h
    by_cases hp : p ∈ ds
    · exact ⟨_, _, hs.duplicate hp⟩
    · have hnew : s.Fresh p := by
        intro q hq he
        exact hp (hs.distinct.perm.mem_iff.mp (List.mem_map.mpr ⟨q, hq, he.symm⟩))
      exact ⟨_, _, hs.fresh hnew⟩

omit [DecidableEq α] in
theorem RunsWithCopies.distinct_length_le {xs ds : List α} {s : State α} (h : RunsWithCopies xs ds s) :
    ds.length ≤ xs.length := by
  induction h with
  | first => rfl
  | duplicate _ _ ih => simp only [List.length_append, List.length_singleton]; omega
  | fresh _ _ ih => simp only [List.length_append, List.length_singleton]; omega

theorem RunsWithCopies.duplicate_legal {xs ds : List α} {s : State α} (h : RunsWithCopies xs ds s)
    {x : α} (hx : x ∈ ds) :
    ∃ l r, expand xs s.tour = l ++ r ∧ expand (xs ++ [x]) s.tour = l ++ x :: r := by
  obtain ⟨l, r, he⟩ := List.append_of_mem (h.distinct.perm.mem_iff.mpr hx)
  have hnd := h.distinct.perm.nodup_iff.mpr h.distinct.nodup
  rw [he] at hnd
  have hl : x ∉ l := fun hx => (List.nodup_append.mp hnd).2.2 x hx x List.mem_cons_self rfl
  have hr : x ∉ r := (List.nodup_cons.mp (List.nodup_append.mp hnd).2.1).1
  refine ⟨expand xs l ++ List.replicate (xs.count x) x, expand xs r, ?_, ?_⟩
  · simp [he, expand, List.flatMap_append, List.append_assoc]
  · have hl' := expand_unchanged xs l x hl
    have hr' := expand_unchanged xs r x hr
    rw [he, expand_append, expand_cons, hl', hr']
    simp [List.count_append, List.replicate_add, List.append_assoc]

theorem RunsWithCopies.fresh_legal {xs ds : List α} {s : State α} (h : RunsWithCopies xs ds s)
    {x : α} (hx : s.Fresh x) :
    ∃ l r, expand xs s.tour = l ++ r ∧ expand (xs ++ [x]) (s.insert x hx).tour = l ++ x :: r := by
  have hn : x ∉ s.tour := by
    intro hm
    obtain ⟨p, hp, he⟩ := List.mem_map.mp hm
    exact hx p hp he.symm
  have hx0 : xs.count x = 0 := List.count_eq_zero.mpr (fun hm =>
    hn (h.distinct.perm.mem_iff.mpr ((h.mem_support x).mpr hm)))
  obtain ⟨l, r, hl, hr⟩ := s.insert_legal x hx
  rw [hl, List.mem_append] at hn
  have hl' := expand_unchanged xs l x (fun h => hn (Or.inl h))
  have hr' := expand_unchanged xs r x (fun h => hn (Or.inr h))
  refine ⟨expand xs l, expand xs r, by simp [hl, expand, List.flatMap_append], ?_⟩
  rw [hr, expand_append, expand_cons, hl', hr']
  simp [List.count_append, hx0]

theorem RunsWithCopies.competitive {xs ds t : List α} {s : State α} (h : RunsWithCopies xs ds s)
    (ht : t.Perm xs) : listCycleLength (expand xs s.tour) ≤ competitiveConstant * listCycleLength t := by
  have hmem (p : α) : p ∈ t.dedup ↔ p ∈ ds := List.mem_dedup.trans
    (ht.mem_iff.trans (h.mem_support p).symm)
  have hperm : t.dedup.Perm ds := by
    apply List.perm_iff_count.mpr
    intro p
    by_cases hp : p ∈ ds
    · have h₀ := List.count_pos_iff.mpr hp
      have h₁ := List.count_pos_iff.mpr ((hmem p).mpr hp)
      have h₂ := List.nodup_iff_count_le_one.mp (List.nodup_dedup t) p
      have h₃ := List.nodup_iff_count_le_one.mp h.distinct.nodup p
      omega
    · rw [List.count_eq_zero.mpr (fun he => hp ((hmem p).mp he)), List.count_eq_zero.mpr hp]
  rw [listCycleLength_expand xs s.tour (fun p hp => (h.mem_support p).mp (h.distinct.perm.mem_iff.mp hp))]
  exact (h.distinct.competitive hperm).trans
    (mul_le_mul_of_nonneg_left (listCycleLength_sublist (List.dedup_sublist t)) competitiveConstant_pos.le)

end DeterministicInsertion
