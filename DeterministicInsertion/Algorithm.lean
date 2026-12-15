module

public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Data.List.Sort
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Tactic

/-!
# The deterministic insertion rule

Addresses encode the ordered tree without rebuilding it. Each branch appends a lexicographic
token of three integers: the side of the parent, the birth exponent (negated on the left),
and the arrival index. A terminal token of side zero places the parent between its two sides.
-/

@[expose] public section

namespace DeterministicInsertion

noncomputable def scale (j : ℤ) : ℝ := (3 / 2 : ℝ) ^ j

theorem scale_pos (j : ℤ) : 0 < scale j := zpow_pos (by norm_num) _

theorem scale_strictMono : StrictMono scale :=
  zpow_right_strictMono₀ (by norm_num)

theorem scale_succ (j : ℤ) : scale (j + 1) = (3 / 2) * scale j := by
  rw [scale, zpow_add_one₀ (by norm_num : (3 / 2 : ℝ) ≠ 0), mul_comm]
  rfl

theorem scale_pred (j : ℤ) : scale (j - 1) = (2 / 3) * scale j := by
  have h := scale_succ (j - 1)
  rw [sub_add_cancel] at h
  linarith

theorem exists_roundUp {d : ℝ} (hd : 0 < d) :
    ∃ j : ℤ, scale (j - 1) < d ∧ d ≤ scale j := by
  obtain ⟨j, hj⟩ := exists_mem_Ioc_zpow hd (by norm_num : 1 < (3 / 2 : ℝ))
  refine ⟨j + 1, ?_⟩
  simpa only [scale, Set.mem_Ioc, add_sub_cancel_right] using hj

noncomputable def roundUp (d : ℝ) (hd : 0 < d) : ℤ :=
  (exists_roundUp hd).choose

theorem roundUp_spec (d : ℝ) (hd : 0 < d) :
    scale (roundUp d hd - 1) < d ∧ d ≤ scale (roundUp d hd) :=
  (exists_roundUp hd).choose_spec

theorem roundUp_le_iff (d : ℝ) (hd : 0 < d) (j : ℤ) :
    roundUp d hd ≤ j ↔ d ≤ scale j := by
  constructor
  · intro h
    exact (roundUp_spec d hd).2.trans (scale_strictMono.monotone h)
  · intro h
    by_contra! h'
    exact (not_lt_of_ge (h.trans (scale_strictMono.monotone (by omega))))
      (roundUp_spec d hd).1

variable {α : Type*}

abbrev OrderToken := ℤ ×ₗ (ℤ ×ₗ ℕ)

def orderToken (side j : ℤ) (age : ℕ) : OrderToken := toLex (side, toLex (j, age))

def terminalToken : OrderToken := orderToken 0 0 0

def branchToken (right : Bool) (j : ℤ) (age : ℕ) : OrderToken :=
  if right then orderToken 1 j age else orderToken (-1) (-j) age

theorem orderToken_lt {s t i j : ℤ} {a b : ℕ} :
    orderToken s i a < orderToken t j b ↔
      s < t ∨ s = t ∧ (i < j ∨ i = j ∧ a < b) := by
  simp only [orderToken, Prod.Lex.toLex_lt_toLex]

structure Entry (α : Type*) where
  point : α
  age : ℕ
  birth : WithTop ℤ
  parent : Option (α × ℕ)
  right : Bool
  address : List OrderToken

def Entry.root (o : α) : Entry α :=
  ⟨o, 0, ⊤, none, true, []⟩

def Entry.At (p : Entry α) (j : ℤ) : Prop := (j : WithTop ℤ) ≤ p.birth

instance (p : Entry α) (j : ℤ) : Decidable (p.At j) :=
  inferInstanceAs (Decidable ((j : WithTop ℤ) ≤ p.birth))

def Entry.key (p : Entry α) : List OrderToken := p.address ++ [terminalToken]

def Entry.before (p q : Entry α) : Prop := p.key < q.key

instance (p q : Entry α) : Decidable (p.before q) :=
  inferInstanceAs (Decidable (p.key < q.key))

def branchKey (right : Bool) (j : ℤ) (age : ℕ) : List OrderToken := [branchToken right j age]

theorem left_branch_before_parent (p suffix : List OrderToken) (j : ℤ) (age : ℕ) :
    p ++ branchKey false j age ++ suffix < p ++ [terminalToken] := by
  rw [List.append_assoc]
  apply List.Lex.append_left
  exact .rel (by simp [branchToken, terminalToken, orderToken_lt] :
    branchToken false j age < terminalToken)

theorem parent_before_right_branch (p suffix : List OrderToken) (j : ℤ) (age : ℕ) :
    p ++ [terminalToken] < p ++ branchKey true j age ++ suffix := by
  rw [List.append_assoc]
  apply List.Lex.append_left
  exact .rel (by simp [branchToken, terminalToken, orderToken_lt] :
    terminalToken < branchToken true j age)

theorem branch_before_of_birth (p u v : List OrderToken) (right : Bool) (j k : ℤ) (a b : ℕ)
    (h : if right then j < k else k < j) :
    p ++ branchKey right j a ++ u < p ++ branchKey right k b ++ v := by
  simp only [List.append_assoc]
  apply List.Lex.append_left
  exact .rel (by cases right <;> simp [branchToken, orderToken_lt] at h ⊢ <;> omega :
    branchToken right j a < branchToken right k b)

theorem branch_before_of_age (p u v : List OrderToken) (right : Bool) (j : ℤ) {a b : ℕ} (h : a < b) :
    p ++ branchKey right j a ++ u < p ++ branchKey right j b ++ v := by
  simp only [List.append_assoc]
  apply List.Lex.append_left
  exact .rel (by cases right <;> simp [branchToken, orderToken_lt, h] :
    branchToken right j a < branchToken right j b)

structure Offer (α : Type*) where
  level : ℤ
  center : Entry α

def Offer.preferred (p q : Offer α) : Prop :=
  p.level < q.level ∨ p.level = q.level ∧ p.center.age ≤ q.center.age

instance (p q : Offer α) : Decidable (p.preferred q) := by
  unfold Offer.preferred
  infer_instance

theorem Offer.preferred_refl (p : Offer α) : p.preferred p := Or.inr ⟨rfl, le_refl _⟩

theorem Offer.preferred_trans {p q r : Offer α} (hp : p.preferred q) (hq : q.preferred r) :
    p.preferred r := by
  unfold Offer.preferred at *
  omega

theorem Offer.preferred_total (p q : Offer α) : p.preferred q ∨ q.preferred p := by
  unfold Offer.preferred
  omega

variable [MetricSpace α]

noncomputable def offer (x : α) (p : Entry α) : Option (Offer α) := by
  classical
  exact if h : 0 < dist p.point x then
    let j := roundUp (dist p.point x) h
    if p.At j then some ⟨j, p⟩ else none
  else none

theorem offer_spec {x : α} {p : Entry α} {c : Offer α} (h : offer x p = some c) :
    c.center = p ∧ p.At c.level ∧
      scale (c.level - 1) < dist p.point x ∧ dist p.point x ≤ scale c.level := by
  classical
  unfold offer at h
  split at h
  next hd =>
    dsimp only at h
    split at h
    next hj =>
      cases h
      exact ⟨rfl, hj, roundUp_spec _ hd⟩
    next => contradiction
  next => contradiction

theorem offer_of_available {x : α} {p : Entry α} {j : ℤ} (hd : 0 < dist p.point x)
    (hp : p.At j) (h : dist p.point x ≤ scale j) :
    ∃ c, offer x p = some c ∧ c.level ≤ j := by
  classical
  have hj := (roundUp_le_iff _ hd j).mpr h
  have he : p.At (roundUp (dist p.point x) hd) :=
    (WithTop.coe_le_coe.mpr hj).trans hp
  refine ⟨⟨_, p⟩, ?_, hj⟩
  unfold offer
  rw [dite_eq_left hd]
  exact ite_eq_left he

noncomputable def bestOffer (x : α) : List (Entry α) → Offer α → Offer α
  | [], best => best
  | p :: ps, best =>
    match offer x p with
    | none => bestOffer x ps best
    | some c => bestOffer x ps (if c.preferred best then c else best)

theorem bestOffer_spec (x : α) (ps : List (Entry α)) (base : Offer α) :
    let best := bestOffer x ps base
    (best = base ∨ ∃ p ∈ ps, offer x p = some best) ∧
      best.preferred base ∧
      ∀ p ∈ ps, ∀ c, offer x p = some c → best.preferred c := by
  induction ps generalizing base with
  | nil => simp [bestOffer, Offer.preferred_refl]
  | cons p ps ih =>
    have hs (next : Offer α)
        (hm : next = base ∨ offer x p = some next)
        (hb : next.preferred base)
        (hc : ∀ c, offer x p = some c → next.preferred c) :
        let best := bestOffer x ps next
        (best = base ∨ ∃ q ∈ p :: ps, offer x q = some best) ∧
          best.preferred base ∧
          ∀ q ∈ p :: ps, ∀ c, offer x q = some c → best.preferred c := by
      obtain ⟨he, hn, ht⟩ := ih next
      refine ⟨?_, Offer.preferred_trans hn hb, ?_⟩
      · rcases he with h | ⟨q, hq, h⟩
        · rcases hm with hm | hm
          · exact Or.inl (h.trans hm)
          · exact Or.inr ⟨p, by simp, by simpa only [h] using hm⟩
        · exact Or.inr ⟨q, List.mem_cons_of_mem _ hq, h⟩
      · intro q hq c h
        rcases List.mem_cons.mp hq with rfl | hq
        · exact Offer.preferred_trans hn (hc c h)
        · exact ht q hq c h
    dsimp only [bestOffer]
    split
    next h =>
      exact hs base (Or.inl rfl) (Offer.preferred_refl _) (by simp [h])
    next c h =>
      by_cases hp : c.preferred base
      · rw [ite_eq_left hp]
        exact hs c (Or.inr h) hp (by simp [h, Offer.preferred_refl])
      · rw [ite_eq_right hp]
        have hb := (Offer.preferred_total c base).resolve_left hp
        exact hs base (Or.inl rfl) (Offer.preferred_refl _) (by
          intro d hd
          cases Option.some.inj (h.symm.trans hd)
          exact hb)

structure State (α : Type*) where
  first : α
  entries : List (Entry α)
  root_mem : Entry.root first ∈ entries

def State.initial (x : α) : State α :=
  ⟨x, [Entry.root x], by simp⟩

def State.tour (s : State α) : List α := s.entries.map Entry.point

def State.Fresh (s : State α) (x : α) : Prop :=
  ∀ p ∈ s.entries, x ≠ p.point

theorem State.dist_pos_of_fresh {s : State α} {x : α} (hx : s.Fresh x)
    {p : Entry α} (hp : p ∈ s.entries) : 0 < dist p.point x :=
  dist_pos.mpr (Ne.symm (hx p hp))

noncomputable def State.rootOffer (s : State α) (x : α) (hx : s.Fresh x) : Offer α :=
  ⟨roundUp _ (s.dist_pos_of_fresh hx s.root_mem), Entry.root s.first⟩

theorem State.offer_root (s : State α) (x : α) (hx : s.Fresh x) :
    offer x (Entry.root s.first) = some (s.rootOffer x hx) := by
  classical
  unfold offer rootOffer
  rw [dite_eq_left (s.dist_pos_of_fresh hx s.root_mem)]
  exact ite_eq_left (by simp [Entry.At, Entry.root])

noncomputable def State.select (s : State α) (x : α) (hx : s.Fresh x) : Offer α :=
  bestOffer x s.entries (s.rootOffer x hx)

theorem State.select_spec (s : State α) (x : α) (hx : s.Fresh x) :
    let c := s.select x hx
    c.center ∈ s.entries ∧ c.center.At c.level ∧
      scale (c.level - 1) < dist c.center.point x ∧ dist c.center.point x ≤ scale c.level ∧
      ∀ p ∈ s.entries, ∀ j, p.At j → dist p.point x ≤ scale j →
        c.level ≤ j ∧ (c.level = j → c.center.age ≤ p.age) := by
  dsimp only
  obtain ⟨hm, _, hb⟩ := bestOffer_spec x s.entries (s.rootOffer x hx)
  change s.select x hx = _ ∨ _ at hm
  obtain ⟨p, hp, ho⟩ : ∃ p ∈ s.entries, offer x p = some (s.select x hx) := by
    rcases hm with hm | hm
    · exact ⟨_, s.root_mem, by simpa only [hm] using s.offer_root x hx⟩
    · exact hm
  obtain ⟨he, hat, hlow, hhigh⟩ := offer_spec ho
  refine ⟨by simpa only [he] using hp, by simpa only [he] using hat,
    by simpa only [he] using hlow, by simpa only [he] using hhigh, ?_⟩
  intro q hq j hj hd
  obtain ⟨c', hc', hle⟩ := offer_of_available (s.dist_pos_of_fresh hx hq) hj hd
  have hq' := (offer_spec hc').1
  have hc := hb q hq c' hc'
  change (s.select x hx).preferred c' at hc
  rcases hc with h | ⟨h, ha⟩
  · omega
  · rw [hq'] at ha
    omega

noncomputable def Entry.child (p : Entry α) (x : α) (age : ℕ) (j : ℤ) : Entry α := by
  classical
  let right := match p.parent with
    | none => true
    | some (a, _) => if dist a p.point ≤ dist a x then p.right else !p.right
  exact ⟨x, age, j, some (p.point, p.age), right, p.address ++ branchKey right j age⟩

noncomputable def State.newEntry (s : State α) (x : α) (hx : s.Fresh x) : Entry α :=
  let c := s.select x hx
  c.center.child x s.entries.length (c.level - 1)

noncomputable def State.insert (s : State α) (x : α) (hx : s.Fresh x) : State α :=
  ⟨s.first, s.entries.orderedInsert Entry.before (s.newEntry x hx),
    by simpa only [List.mem_orderedInsert] using
      (Or.inr s.root_mem : Entry.root s.first = s.newEntry x hx ∨ _)⟩

theorem State.insert_legal (s : State α) (x : α) (hx : s.Fresh x) :
    ∃ l r, s.tour = l ++ r ∧ (s.insert x hx).tour = l ++ x :: r := by
  let e := s.newEntry x hx
  let l := s.entries.takeWhile (fun p => ¬ e.before p)
  let r := s.entries.dropWhile (fun p => ¬ e.before p)
  refine ⟨l.map Entry.point, r.map Entry.point, ?_, ?_⟩
  · have h : l ++ r = s.entries := List.takeWhile_append_dropWhile
    rw [← List.map_append, h]
    rfl
  · change (s.entries.orderedInsert Entry.before e).map Entry.point = _
    rw [List.orderedInsert_eq_take_drop, List.map_append, List.map_cons]
    rfl

def State.Separated (s : State α) : Prop :=
  ∀ p ∈ s.entries, ∀ q ∈ s.entries, p ≠ q →
    ∀ j, p.At j → q.At j → scale j < dist p.point q.point

theorem State.initial_separated (x : α) : (State.initial x).Separated := by
  intro p hp q hq
  simp [initial] at hp hq
  simp [hp, hq]

theorem State.newEntry_separated {s : State α} {x : α} (hx : s.Fresh x)
    {p : Entry α} (hp : p ∈ s.entries) {j : ℤ} (hj : p.At j)
    (he : (s.newEntry x hx).At j) : scale j < dist p.point x := by
  by_contra! hd
  have hle := ((s.select_spec x hx).2.2.2.2 p hp j hj hd).1
  change (j : WithTop ℤ) ≤ ((s.select x hx).level - 1 : ℤ) at he
  have := WithTop.coe_le_coe.mp he
  omega

theorem State.insert_separated {s : State α} (hs : s.Separated) (x : α) (hx : s.Fresh x) :
    (s.insert x hx).Separated := by
  intro p hp q hq hn j hj hk
  simp only [insert, List.mem_orderedInsert] at hp hq
  rcases hp with rfl | hp <;> rcases hq with rfl | hq
  · exact (hn rfl).elim
  · rw [dist_comm]
    exact s.newEntry_separated hx hq hk hj
  · exact s.newEntry_separated hx hp hj hk
  · exact hs p hp q hq hn j hj hk

theorem State.birth_bounds (s : State α) (x : α) (hx : s.Fresh x) :
    let c := s.select x hx
    scale (c.level - 1) < dist c.center.point x ∧ dist c.center.point x ≤ scale c.level :=
  ⟨(s.select_spec x hx).2.2.1, (s.select_spec x hx).2.2.2.1⟩

theorem State.older_center_avoided (s : State α) (x : α) (hx : s.Fresh x)
    {p : Entry α} (hp : p ∈ s.entries) (hj : p.At (s.select x hx).level)
    (ha : p.age < (s.select x hx).center.age) :
    scale (s.select x hx).level < dist p.point x := by
  by_contra! h
  exact (not_le_of_gt ha) (((s.select_spec x hx).2.2.2.2 p hp _ hj h).2 rfl)

theorem State.insert_perm (s : State α) (x : α) (hx : s.Fresh x) :
    List.Perm (s.insert x hx).tour (x :: s.tour) :=
  (List.perm_orderedInsert Entry.before _ _).map Entry.point

theorem State.mem_insert {s : State α} {x : α} (hx : s.Fresh x) {p : Entry α} :
    p ∈ (s.insert x hx).entries ↔ p = s.newEntry x hx ∨ p ∈ s.entries :=
  List.mem_orderedInsert Entry.before

@[simp] theorem State.insert_length (s : State α) (x : α) (hx : s.Fresh x) :
    (s.insert x hx).entries.length = s.entries.length + 1 :=
  List.orderedInsert_length Entry.before _ _

def State.AgesBounded (s : State α) : Prop :=
  ∀ p ∈ s.entries, p.age < s.entries.length

def State.ParentInvariant (s : State α) : Prop :=
  ∀ p ∈ s.entries, p = Entry.root s.first ∨
    ∃ a ∈ s.entries, ∃ j : ℤ,
      p = a.child p.point p.age (j - 1) ∧ p.birth = (j - 1 : ℤ) ∧
      a.age < p.age ∧ a.At j ∧
      scale (j - 1) < dist a.point p.point ∧ dist a.point p.point ≤ scale j ∧
      ∀ u ∈ s.entries, u.age < a.age → u.At j → scale j < dist u.point p.point

omit [MetricSpace α] in
theorem State.initial_agesBounded (o : α) : (State.initial o).AgesBounded := by
  intro p hp
  simp [initial] at hp
  simp [hp, initial, Entry.root]

theorem State.insert_agesBounded {s : State α} (hs : s.AgesBounded) (x : α) (hx : s.Fresh x) :
    (s.insert x hx).AgesBounded := by
  intro p hp
  rw [s.insert_length x hx]
  rcases (State.mem_insert hx).mp hp with rfl | hp
  · exact Nat.lt_succ_self _
  · exact Nat.lt_succ_of_lt (hs p hp)

theorem State.initial_parentInvariant (o : α) : (State.initial o).ParentInvariant := by
  intro p hp
  exact Or.inl (List.mem_singleton.mp hp)

theorem State.insert_parentInvariant {s : State α} (hs : s.AgesBounded) (ht : s.ParentInvariant)
    (x : α) (hx : s.Fresh x) : (s.insert x hx).ParentInvariant := by
  intro p hp
  rcases (State.mem_insert hx).mp hp with rfl | hp
  · right
    obtain ⟨ha, hat, hl, hh, _⟩ := s.select_spec x hx
    refine ⟨(s.select x hx).center, (State.mem_insert hx).mpr (Or.inr ha),
      (s.select x hx).level, rfl, rfl, hs _ ha, hat, hl, hh, ?_⟩
    intro u hu hi hj
    rcases (State.mem_insert hx).mp hu with rfl | hu
    · exact (not_lt_of_ge (hs _ ha).le hi).elim
    · exact s.older_center_avoided x hx hu hj hi
  · rcases ht p hp with h | ⟨a, ha, j, hparent, hbirth, hage, hat, hlo, hhi, hold⟩
    · exact Or.inl h
    · refine Or.inr ⟨a, (State.mem_insert hx).mpr (Or.inr ha), j,
        hparent, hbirth, hage, hat, hlo, hhi, ?_⟩
      intro u hu huage hj
      rcases (State.mem_insert hx).mp hu with rfl | hu
      · exact (not_lt_of_ge (hs _ ha).le huage).elim
      · exact hold u hu huage hj

/-- Every constructor depends only on the current state and the newly arrived point. -/
inductive Runs : List α → State α → Prop
  | first (x : α) : Runs [x] (State.initial x)
  | next {xs : List α} {s : State α} {x : α} :
      Runs xs s → (hx : s.Fresh x) → Runs (xs ++ [x]) (s.insert x hx)

theorem Runs.perm {xs : List α} {s : State α} (h : Runs xs s) : List.Perm s.tour xs := by
  induction h with
  | first => rfl
  | next _ hx ih =>
    exact (State.insert_perm _ _ hx).trans ((ih.cons _).trans (List.perm_append_singleton _ _).symm)

theorem Runs.exists_of_nodup {xs : List α} (hne : xs ≠ []) (hd : xs.Nodup) :
    ∃ s : State α, Runs xs s := by
  induction xs using List.reverseRecOn with
  | nil => exact (hne rfl).elim
  | append_singleton ys x ih =>
    by_cases h : ys = []
    · subst ys
      exact ⟨_, .first x⟩
    · obtain ⟨s, hs⟩ := ih h (List.nodup_append.mp hd).1
      have hx : s.Fresh x := by
        intro p hp he
        have hm : x ∈ s.tour := List.mem_map.mpr ⟨p, hp, he.symm⟩
        exact (List.disjoint_of_nodup_append hd) (hs.perm.mem_iff.mp hm) (by simp)
      exact ⟨_, hs.next hx⟩

theorem Runs.hierarchy {xs : List α} {s : State α} (h : Runs xs s) :
    s.Separated ∧ s.AgesBounded ∧ s.ParentInvariant := by
  induction h with
  | first x => exact ⟨State.initial_separated x, State.initial_agesBounded x,
      State.initial_parentInvariant x⟩
  | next _ hx ih =>
    exact ⟨State.insert_separated ih.1 _ hx, State.insert_agesBounded ih.2.1 _ hx,
      State.insert_parentInvariant ih.2.1 ih.2.2 _ hx⟩

theorem ancestor_radius (p : ℕ → α) (j : ℤ) (n : ℕ)
    (h : ∀ i < n, dist (p i) (p (i + 1)) ≤ scale (j - i)) :
    dist (p 0) (p n) ≤ 3 * (scale j - scale (j - n)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h₀ := ih (fun i hi => h i (by omega))
    have h₁ := h n (Nat.lt_succ_self n)
    have h₂ := dist_triangle (p 0) (p n) (p (n + 1))
    have h₃ : scale (j - ↑(n + 1)) = (2 / 3) * scale (j - n) := by
      rw [show j - ↑(n + 1) = j - ↑n - 1 by omega, scale_pred]
    rw [h₃]
    linarith

end DeterministicInsertion
