module

public import DeterministicInsertion.Online

/-!
# The algorithm only uses distances

Relabeling the requests by a map that preserves the distances between them commutes with
`onlineTour` (`onlineTour_map`). Thus the tour depends on the requests only through their
distances (and the order of their arrival), as for an online algorithm that learns only the
distances from each new request to the earlier ones.
-/

@[expose] public section

open scoped Classical

namespace DeterministicInsertion

variable {α β : Type*}

/-- Relabel the point of an entry, and the point of its recorded parent, by `f`. -/
def Entry.map (f : α → β) (p : Entry α) : Entry β :=
  ⟨f p.point, p.age, p.birth, p.parent.map (Prod.map f id), p.right, p.address⟩

@[simp] theorem Entry.map_point (f : α → β) (p : Entry α) : (p.map f).point = f p.point := rfl

@[simp] theorem Entry.map_age (f : α → β) (p : Entry α) : (p.map f).age = p.age := rfl

theorem Entry.map_root (f : α → β) (o : α) : (Entry.root o).map f = Entry.root (f o) := rfl

theorem Entry.map_at (f : α → β) (p : Entry α) (j : ℤ) : (p.map f).At j ↔ p.At j := Iff.rfl

theorem Entry.map_before (f : α → β) (p q : Entry α) :
    (p.map f).before (q.map f) ↔ p.before q := Iff.rfl

/-- Relabel the center of an offer by `f`. -/
def Offer.map (f : α → β) (c : Offer α) : Offer β := ⟨c.level, c.center.map f⟩

theorem Offer.map_preferred (f : α → β) (c d : Offer α) :
    (c.map f).preferred (d.map f) ↔ c.preferred d := Iff.rfl

theorem roundUp_congr {d e : ℝ} (h : d = e) (hd : 0 < d) (he : 0 < e) :
    roundUp d hd = roundUp e he := by
  subst h
  rfl

theorem orderedInsert_map {r : α → α → Prop} {s : β → β → Prop} [DecidableRel r]
    [DecidableRel s] (g : α → β) (hg : ∀ a b, s (g a) (g b) ↔ r a b) (a : α) (l : List α) :
    (l.map g).orderedInsert s (g a) = (l.orderedInsert r a).map g := by
  induction l with
  | nil => simp
  | cons b l ih =>
    by_cases h : r a b
    · simp [h, hg]
    · simp [h, hg, ih]

/-- The points of `l` are relabeled by `f`, and `f` is injective on them, when `f` preserves
the distances between them. -/
theorem eq_of_dist_map [MetricSpace α] [MetricSpace β] {f : α → β} {S : Set α}
    (hf : ∀ a ∈ S, ∀ b ∈ S, dist (f a) (f b) = dist a b) {a b : α} (ha : a ∈ S) (hb : b ∈ S)
    (h : f a = f b) : a = b := by
  have := hf a ha b hb
  rw [h, dist_self] at this
  exact dist_eq_zero.mp this.symm

theorem count_map_of_injOn [DecidableEq α] [DecidableEq β] {f : α → β} {p : α} {l : List α}
    (hf : ∀ a ∈ l, f a = f p → a = p) : (l.map f).count (f p) = l.count p := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have ih' := ih fun b hb => hf b (List.mem_cons_of_mem _ hb)
    by_cases ha : a = p
    · subst ha
      simp [ih']
    · have hfa : f a ≠ f p := fun h => ha (hf a List.mem_cons_self h)
      simp [ha, hfa, ih']

theorem expand_map [DecidableEq α] [DecidableEq β] {f : α → β} {xs w : List α}
    (hf : ∀ a ∈ xs, ∀ p ∈ w, f a = f p → a = p) :
    expand (xs.map f) (w.map f) = (expand xs w).map f := by
  simp only [expand, List.flatMap_map, List.map_flatMap, List.map_replicate]
  refine List.flatMap_congr fun p hp => ?_
  rw [count_map_of_injOn fun a ha => hf a ha p hp]

/-- Relabel all points of a state by `f`. -/
def State.map (f : α → β) (s : State α) : State β :=
  ⟨f s.first, s.entries.map (Entry.map f), by
    simpa only [Entry.map_root] using List.mem_map_of_mem (f := Entry.map f) s.root_mem⟩

theorem State.ext' {s t : State α} (h₁ : s.first = t.first) (h₂ : s.entries = t.entries) :
    s = t := by
  cases s
  cases t
  cases h₁
  cases h₂
  rfl

theorem State.map_tour (f : α → β) (s : State α) : (s.map f).tour = s.tour.map f := by
  simp [State.map, State.tour, Function.comp_def]

theorem State.map_initial (f : α → β) (x : α) : (State.initial x).map f = State.initial (f x) :=
  State.ext' rfl rfl

/-- Every point recorded in the state lies in `S`. -/
def State.Supported (s : State α) (S : Set α) : Prop :=
  s.first ∈ S ∧ ∀ p ∈ s.entries, p.point ∈ S ∧ ∀ q ∈ p.parent, q.1 ∈ S

section Metric

variable [MetricSpace α] [MetricSpace β]

theorem offer_map {f : α → β} {x : α} {p : Entry α}
    (h : dist (f p.point) (f x) = dist p.point x) :
    offer (f x) (p.map f) = (offer x p).map (Offer.map f) := by
  have h' : dist (p.map f).point (f x) = dist p.point x := h
  unfold offer
  by_cases hd : 0 < dist p.point x
  · have hd' : 0 < dist (p.map f).point (f x) := h' ▸ hd
    rw [dite_eq_left hd', dite_eq_left hd]
    dsimp only
    rw [roundUp_congr h' hd' hd]
    by_cases hj : p.At (roundUp (dist p.point x) hd)
    · have hj' : (p.map f).At (roundUp (dist p.point x) hd) := hj
      rw [ite_eq_left hj', ite_eq_left hj, Option.map_some]
      rfl
    · have hj' : ¬ (p.map f).At (roundUp (dist p.point x) hd) := hj
      rw [ite_eq_right hj', ite_eq_right hj, Option.map_none]
  · have hd' : ¬ 0 < dist (p.map f).point (f x) := h' ▸ hd
    rw [dite_eq_right hd', dite_eq_right hd, Option.map_none]

theorem bestOffer_map {f : α → β} {x : α} {ps : List (Entry α)} (base : Offer α)
    (h : ∀ p ∈ ps, dist (f p.point) (f x) = dist p.point x) :
    bestOffer (f x) (ps.map (Entry.map f)) (base.map f) = (bestOffer x ps base).map f := by
  induction ps generalizing base with
  | nil => rfl
  | cons p ps ih =>
    have ht : ∀ q ∈ ps, dist (f q.point) (f x) = dist q.point x :=
      fun q hq => h q (List.mem_cons_of_mem _ hq)
    simp only [List.map_cons, bestOffer]
    rw [offer_map (h p List.mem_cons_self)]
    cases hc : offer x p with
    | none => exact ih base ht
    | some c =>
      have hs : (if (c.map f).preferred (base.map f) then c.map f else base.map f) =
          (if c.preferred base then c else base).map f := by
        by_cases hp : c.preferred base
        · rw [ite_eq_left ((Offer.map_preferred f c base).mpr hp), ite_eq_left hp]
        · rw [ite_eq_right (fun h' => hp ((Offer.map_preferred f c base).mp h')), ite_eq_right hp]
      simp only [Option.map_some]
      rw [hs]
      exact ih _ ht

section Step

variable {f : α → β} {S : Set α} (hf : ∀ a ∈ S, ∀ b ∈ S, dist (f a) (f b) = dist a b)
include hf

theorem State.map_fresh {s : State α} (hs : s.Supported S) {x : α} (hx : x ∈ S) :
    (s.map f).Fresh (f x) ↔ s.Fresh x := by
  constructor
  · intro h p hp he
    exact h (p.map f) (List.mem_map_of_mem hp) (by rw [he]; rfl)
  · intro h q hq he
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
    exact h p hp (eq_of_dist_map hf hx (hs.2 p hp).1 he)

theorem State.map_select {s : State α} (hs : s.Supported S) {x : α} (hx : x ∈ S)
    (hfx : s.Fresh x) (hfx' : (s.map f).Fresh (f x)) :
    (s.map f).select (f x) hfx' = (s.select x hfx).map f := by
  have hr : (s.map f).rootOffer (f x) hfx' = (s.rootOffer x hfx).map f := by
    change (⟨_, Entry.root (f s.first)⟩ : Offer β) = ⟨_, (Entry.root s.first).map f⟩
    rw [Entry.map_root]
    congr 1
    exact roundUp_congr (hf _ hs.1 x hx) ((s.map f).dist_pos_of_fresh hfx' (s.map f).root_mem)
      (s.dist_pos_of_fresh hfx s.root_mem)
  unfold State.select
  rw [hr]
  exact bestOffer_map _ fun p hp => hf _ (hs.2 p hp).1 x hx

theorem Entry.map_child {p : Entry α} (hp : p.point ∈ S) (hq : ∀ q ∈ p.parent, q.1 ∈ S)
    {x : α} (hx : x ∈ S) (age : ℕ) (j : ℤ) :
    (p.map f).child (f x) age j = (p.child x age j).map f := by
  unfold Entry.child
  rcases hpar : p.parent with _ | ⟨a, n⟩
  · simp only [Entry.map, hpar, Option.map_none, Option.map_some]
    rfl
  · have ha : a ∈ S := hq (a, n) hpar
    simp only [Entry.map, hpar, Option.map_some, Prod.map, id]
    rw [hf a ha _ hp, hf a ha x hx]

theorem State.map_insert {s : State α} (hs : s.Supported S) {x : α} (hx : x ∈ S)
    (hfx : s.Fresh x) (hfx' : (s.map f).Fresh (f x)) :
    (s.map f).insert (f x) hfx' = (s.insert x hfx).map f := by
  have hsel := State.map_select hf hs hx hfx hfx'
  have hc := (s.select_spec x hfx).1
  have hn : (s.map f).newEntry (f x) hfx' = (s.newEntry x hfx).map f := by
    unfold State.newEntry
    dsimp only
    rw [hsel]
    change ((s.select x hfx).center.map f).child (f x) (s.entries.map (Entry.map f)).length
        ((s.select x hfx).level - 1) = _
    rw [List.length_map]
    exact Entry.map_child hf (hs.2 _ hc).1 (hs.2 _ hc).2 hx _ _
  refine State.ext' rfl ?_
  change (s.entries.map (Entry.map f)).orderedInsert Entry.before ((s.map f).newEntry (f x) hfx') =
    (s.entries.orderedInsert Entry.before (s.newEntry x hfx)).map (Entry.map f)
  rw [hn]
  exact orderedInsert_map _ (Entry.map_before f) _ _

end Step

omit [MetricSpace α] [MetricSpace β] in
theorem State.supported_initial {S : Set α} {x : α} (hx : x ∈ S) :
    (State.initial x).Supported S :=
  ⟨hx, fun p hp => by
    rw [State.initial, List.mem_singleton] at hp
    subst hp
    exact ⟨hx, fun q hq => by simp [Entry.root] at hq⟩⟩

theorem State.supported_insert {S : Set α} {s : State α} (hs : s.Supported S) {x : α}
    (hx : x ∈ S) (hfx : s.Fresh x) : (s.insert x hfx).Supported S := by
  refine ⟨hs.1, fun p hp => ?_⟩
  rcases (List.mem_orderedInsert Entry.before).mp hp with rfl | hp
  · have hc := (s.select_spec x hfx).1
    refine ⟨hx, fun q hq => ?_⟩
    simp only [State.newEntry, Entry.child, Option.mem_def, Option.some.injEq] at hq
    rw [← hq]
    exact (hs.2 _ hc).1
  · exact hs.2 p hp

variable [DecidableEq α] [DecidableEq β]

omit [DecidableEq α] in
theorem onlineCore_supported {xs : List α} {s : State α} (h : onlineCore xs = some s) :
    s.Supported {a | a ∈ xs} := by
  induction xs using List.reverseRecOn generalizing s with
  | nil => simp [onlineCore] at h
  | append_singleton xs x ih =>
    have hmono : ∀ {t : State α}, t.Supported {a | a ∈ xs} → t.Supported {a | a ∈ xs ++ [x]} :=
      fun {t} ht => ⟨List.mem_append_left _ ht.1, fun p hp =>
        ⟨List.mem_append_left _ (ht.2 p hp).1,
          fun q hq => List.mem_append_left _ ((ht.2 p hp).2 q hq)⟩⟩
    have hx : x ∈ {a | a ∈ xs ++ [x]} := List.mem_append_right _ (List.mem_singleton_self x)
    unfold onlineCore at h
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil] at h
    change onlineStep (onlineCore xs) x = some s at h
    cases hc : onlineCore xs with
    | none =>
      rw [hc, onlineStep] at h
      cases h
      exact State.supported_initial hx
    | some t =>
      rw [hc, onlineStep] at h
      by_cases hfx : t.Fresh x
      · rw [dite_eq_left hfx] at h
        cases h
        exact State.supported_insert (hmono (ih hc)) hx hfx
      · rw [dite_eq_right hfx] at h
        cases h
        exact hmono (ih hc)

omit [DecidableEq α] [DecidableEq β] in
theorem onlineCore_map {f : α → β} {xs : List α}
    (hf : ∀ a ∈ xs, ∀ b ∈ xs, dist (f a) (f b) = dist a b) :
    onlineCore (xs.map f) = (onlineCore xs).map (State.map f) := by
  induction xs using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs x ih =>
    have hf' : ∀ a ∈ xs, ∀ b ∈ xs, dist (f a) (f b) = dist a b :=
      fun a ha b hb => hf a (List.mem_append_left _ ha) b (List.mem_append_left _ hb)
    have hx : x ∈ {a | a ∈ xs ++ [x]} := List.mem_append_right _ (List.mem_singleton_self x)
    have hS : ∀ a ∈ {a | a ∈ xs ++ [x]}, ∀ b ∈ {a | a ∈ xs ++ [x]},
        dist (f a) (f b) = dist a b := hf
    have hstep : onlineCore (xs ++ [x]) = onlineStep (onlineCore xs) x := by
      unfold onlineCore
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hstep' : onlineCore (xs.map f ++ [f x]) = onlineStep (onlineCore (xs.map f)) (f x) := by
      unfold onlineCore
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [List.map_append, List.map_singleton, hstep', hstep, ih hf']
    cases hc : onlineCore xs with
    | none =>
      simp only [Option.map_none, onlineStep, Option.map_some, State.map_initial]
    | some t =>
      have ht : t.Supported {a | a ∈ xs ++ [x]} :=
        let h₀ := onlineCore_supported hc
        ⟨List.mem_append_left _ h₀.1, fun p hp =>
          ⟨List.mem_append_left _ (h₀.2 p hp).1,
            fun q hq => List.mem_append_left _ ((h₀.2 p hp).2 q hq)⟩⟩
      simp only [Option.map_some, onlineStep]
      by_cases hfx : t.Fresh x
      · have hfx' : (t.map f).Fresh (f x) := (State.map_fresh hS ht hx).mpr hfx
        rw [dite_eq_left hfx', dite_eq_left hfx, Option.map_some, State.map_insert hS ht hx hfx hfx']
      · have hfx' : ¬ (t.map f).Fresh (f x) := fun h => hfx ((State.map_fresh hS ht hx).mp h)
        rw [dite_eq_right hfx', dite_eq_right hfx, Option.map_some]

/-- The tour depends on the requests only through their distances: relabeling the requests
by a map that preserves the distances between them relabels the tour in the same way. -/
theorem onlineTour_map {f : α → β} {xs : List α}
    (hf : ∀ a ∈ xs, ∀ b ∈ xs, dist (f a) (f b) = dist a b) :
    onlineTour (xs.map f) = (onlineTour xs).map f := by
  unfold onlineTour
  rw [onlineCore_map hf]
  cases hc : onlineCore xs with
  | none => rfl
  | some s =>
    have hs := onlineCore_supported hc
    simp only [Option.map_some, State.map_tour]
    refine expand_map fun a ha p hp h => ?_
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
    exact eq_of_dist_map (S := {a | a ∈ xs}) hf ha (hs.2 e he).1 h

end Metric

end DeterministicInsertion
