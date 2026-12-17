module

public import DeterministicInsertion.Repeats
public import DeterministicInsertion.Binary

/-! The single prefix algorithm, with a binary implementation of each distinct update. -/

@[expose] public section

open scoped Classical

namespace DeterministicInsertion

variable {α : Type*} [MetricSpace α] [DecidableEq α]

noncomputable def onlineStep : Option (State α) → α → Option (State α)
  | none, x => some (State.initial x)
  | some s, x => if h : s.Fresh x then some (s.insert x h) else some s

noncomputable def onlineCore (xs : List α) : Option (State α) :=
  xs.foldl onlineStep none

noncomputable def onlineTour (xs : List α) : List α :=
  match onlineCore xs with
  | none => []
  | some s => expand xs s.tour

omit [DecidableEq α] in
theorem RunsWithCopies.core {xs ds : List α} {s : State α} (h : RunsWithCopies xs ds s) :
    onlineCore xs = some s := by
  induction h with
  | first => rfl
  | @duplicate xs ds s p h hp ih =>
    have hn : ¬ s.Fresh p := by
      intro hf
      obtain ⟨q, hq, he⟩ := List.mem_map.mp (h.distinct.perm.mem_iff.mpr hp)
      exact hf q hq he.symm
    change (xs ++ [p]).foldl onlineStep none = _
    rw [List.foldl_append]
    change onlineStep (onlineCore xs) p = _
    rw [ih, onlineStep, dite_eq_right hn]
  | @fresh xs ds s p h hp ih =>
    change (xs ++ [p]).foldl onlineStep none = _
    rw [List.foldl_append]
    change onlineStep (onlineCore xs) p = _
    rw [ih, onlineStep, dite_eq_left hp]

theorem RunsWithCopies.tour {xs ds : List α} {s : State α} (h : RunsWithCopies xs ds s) :
    onlineTour xs = expand xs s.tour := by
  unfold onlineTour
  rw [h.core]

theorem onlineTour_legal (xs : List α) (x : α) :
    ∃ l r, onlineTour xs = l ++ r ∧ onlineTour (xs ++ [x]) = l ++ x :: r := by
  by_cases h : xs = []
  · subst xs
    exact ⟨[], [], rfl, by simp [onlineTour, onlineCore, onlineStep, expand, State.initial, State.tour, Entry.root]⟩
  obtain ⟨ds, s, hs⟩ := RunsWithCopies.exists h
  rw [hs.tour]
  by_cases hx : x ∈ ds
  · rw [(hs.duplicate hx).tour]
    exact hs.duplicate_legal hx
  · have hf : s.Fresh x := by
      intro q hq he
      exact hx (hs.distinct.perm.mem_iff.mp (List.mem_map.mpr ⟨q, hq, he.symm⟩))
    rw [(hs.fresh hf).tour]
    exact hs.fresh_legal hf

theorem onlineTour_perm (xs : List α) : (onlineTour xs).Perm xs := by
  induction xs using List.reverseRecOn with
  | nil => exact List.Perm.refl _
  | append_singleton ys x ih =>
    obtain ⟨l, r, h0, h1⟩ := onlineTour_legal ys x
    rw [h0] at ih
    rw [h1]
    have h₀ : (l ++ x :: r).Perm (x :: (l ++ r)) :=
      (show (l ++ x :: r).Perm ((x :: r) ++ l) from List.perm_append_comm).trans
        (List.Perm.cons x List.perm_append_comm)
    exact h₀.trans ((ih.cons x).trans (List.perm_append_singleton _ _).symm)

theorem onlineTour_competitive {xs t : List α} (ht : t.Perm xs) :
    listCycleLength (onlineTour xs) ≤ competitiveConstant * listCycleLength t := by
  by_cases h : xs = []
  · subst xs
    rw [ht.eq_nil]
    simp [onlineTour, onlineCore, listCycleLength]
  obtain ⟨ds, s, hs⟩ := RunsWithCopies.exists h
  rw [hs.tour]
  exact hs.competitive ht

theorem onlineCore_entry_length_le {xs : List α} {s : State α} (h : onlineCore xs = some s) :
    s.entries.length ≤ xs.length := by
  have hne : xs ≠ [] := by rintro rfl; simp [onlineCore] at h
  obtain ⟨ds, u, hu⟩ := RunsWithCopies.exists hne
  rw [hu.core] at h
  obtain rfl := Option.some.inj h
  have he := hu.distinct.perm.length_eq
  rw [State.tour, List.length_map] at he
  exact he.trans_le hu.distinct_length_le

theorem onlineCore_entry_mem {xs : List α} {s : State α} (h : onlineCore xs = some s)
    {p : Entry α} (hp : p ∈ s.entries) : p.point ∈ xs := by
  have hne : xs ≠ [] := by rintro rfl; simp [onlineCore] at h
  obtain ⟨ds, u, hu⟩ := RunsWithCopies.exists hne
  rw [hu.core] at h
  obtain rfl := Option.some.inj h
  exact (hu.mem_support _).mp (hu.distinct.perm.mem_iff.mp (List.mem_map.mpr ⟨p, hp, rfl⟩))

omit [DecidableEq α] in
theorem onlineCore_runs {xs : List α} {s : State α} (h : onlineCore xs = some s) :
    ∃ ds, Runs ds s := by
  classical
  have hne : xs ≠ [] := by rintro rfl; simp [onlineCore] at h
  obtain ⟨ds, u, hu⟩ := RunsWithCopies.exists hne
  rw [hu.core] at h
  obtain rfl := Option.some.inj h
  exact ⟨ds, hu.distinct⟩

omit [DecidableEq α] in
/-- For an exact oracle, a zero numerator detects equal points. -/
theorem distance_num_eq_zero_iff (d : α → α → BinaryDistance)
    (hval : ∀ a b, ((d a b).value : ℝ) = dist a b) (hden : ∀ a b, 0 < (d a b).den) (a b : α) :
    (d a b).num = 0 ↔ a = b := by
  rw [← (dist_eq_zero (x := a) (y := b)), ← hval]
  have hd : (0 : ℝ) < (d a b).den := by exact_mod_cast hden a b
  simp [BinaryDistance.value, div_eq_zero_iff, hd.ne']

def binaryRepeated (d : α → α → BinaryDistance) (s : State α) (x : α) : Bool :=
  s.entries.any fun p => (d p.point x).num == 0

omit [DecidableEq α] in
theorem binaryRepeated_iff (d : α → α → BinaryDistance) (s : State α) (x : α)
    (hval : ∀ a b, ((d a b).value : ℝ) = dist a b) (hden : ∀ a b, 0 < (d a b).den) :
    binaryRepeated d s x ↔ x ∈ s.tour := by
  simp only [binaryRepeated, List.any_eq_true, beq_iff_eq, distance_num_eq_zero_iff d hval hden,
    State.tour, List.mem_map]

def binaryOnlineStep (d : α → α → BinaryDistance) (B : ℕ) (previous : Option (State α)) (x : α) :
    Option (Option (State α)) :=
  match previous with
  | none => some (some (State.initial x))
  | some s => if binaryRepeated d s x then some (some s) else (binaryInsert d B s x).map some

theorem binaryOnlineStep_eq_local (d : α → α → BinaryDistance) (B : ℕ) (previous : Option (State α)) (x : α)
    (hval : ∀ a b, ((d a b).value : ℝ) = dist a b) (hden : ∀ a b, 0 < (d a b).den)
    (hfit : ∀ s, previous = some s → ∀ p ∈ s.entries, (d p.point x).Fits B) :
    binaryOnlineStep d B previous x = some (onlineStep previous x) := by
  cases previous with
  | none => rfl
  | some s =>
    by_cases h : x ∈ s.tour
    · have hnot : ¬ s.Fresh x := by
        intro hx
        obtain ⟨p, hp, he⟩ := List.mem_map.mp h
        exact hx p hp he.symm
      simp [binaryOnlineStep, onlineStep, (binaryRepeated_iff d s x hval hden).mpr h, hnot]
    · have hf : s.Fresh x := by
        intro p hp he
        exact h (List.mem_map.mpr ⟨p, hp, he.symm⟩)
      have h' := (not_congr (binaryRepeated_iff d s x hval hden)).mpr h
      simp [binaryOnlineStep, onlineStep, h', hf, binaryInsert_eq d s x hf hval hden (hfit s rfl)]

theorem binaryOnlineStep_eq (d : α → α → BinaryDistance) (B : ℕ) (previous : Option (State α)) (x : α)
    (hval : ∀ a b, ((d a b).value : ℝ) = dist a b) (hden : ∀ a b, 0 < (d a b).den)
    (hfit : ∀ a b, (d a b).Fits B) :
    binaryOnlineStep d B previous x = some (onlineStep previous x) :=
  binaryOnlineStep_eq_local d B previous x hval hden (fun _ _ _ _ => hfit _ _)

def binaryCore (d : α → α → BinaryDistance) (B : ℕ) (xs : List α) : Option (Option (State α)) :=
  xs.foldl (fun A x => match A with
    | none => none
    | some A => binaryOnlineStep d B A x) (some none)

theorem binaryCore_eq (d : α → α → BinaryDistance) (B : ℕ) (xs : List α)
    (hval : ∀ a b, ((d a b).value : ℝ) = dist a b) (hden : ∀ a b, 0 < (d a b).den)
    (hfit : ∀ a b, (d a b).Fits B) :
    binaryCore d B xs = some (onlineCore xs) := by
  induction xs using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs x ih =>
    simp only [binaryCore, onlineCore, List.foldl_append, List.foldl_cons, List.foldl_nil] at ih ⊢
    rw [ih]
    exact binaryOnlineStep_eq d B _ x hval hden hfit

/-- The tour with its repeated requests, computed from distances only: each point `p` of `word`
is written once for each arrival at distance zero from `p`. For an exact oracle this is
`expand arrivals word` (`distanceExpand_eq`), which counts the arrivals with decidable equality
of points. -/
def distanceExpand (d : α → α → BinaryDistance) (arrivals word : List α) : List α :=
  word.flatMap fun p => List.replicate (arrivals.countP fun y => (d p y).num == 0) p

theorem distanceExpand_eq (d : α → α → BinaryDistance)
    (hval : ∀ a b, ((d a b).value : ℝ) = dist a b) (hden : ∀ a b, 0 < (d a b).den)
    (arrivals word : List α) : distanceExpand d arrivals word = expand arrivals word := by
  unfold distanceExpand expand
  congr 1
  funext p
  simp only [List.count]
  congr 1
  apply List.countP_congr
  intro y _
  simp only [beq_iff_eq]
  exact (distance_num_eq_zero_iff d hval hden p y).trans eq_comm

def binaryTour (d : α → α → BinaryDistance) (B : ℕ) (xs : List α) : Option (List α) :=
  (binaryCore d B xs).map fun
    | none => []
    | some s => distanceExpand d xs s.tour

theorem binaryTour_eq (d : α → α → BinaryDistance) (B : ℕ) (xs : List α)
    (hval : ∀ a b, ((d a b).value : ℝ) = dist a b) (hden : ∀ a b, 0 < (d a b).den)
    (hfit : ∀ a b, (d a b).Fits B) :
    binaryTour d B xs = some (onlineTour xs) := by
  rw [binaryTour, binaryCore_eq d B xs hval hden hfit, Option.map_some, onlineTour]
  cases onlineCore xs with
  | none => rfl
  | some s => exact congrArg some (distanceExpand_eq d hval hden xs s.tour)

end DeterministicInsertion
