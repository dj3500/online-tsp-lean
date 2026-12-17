module

public import DeterministicInsertion.TourTree

/-!
# The unit-cost implementation

This file implements the algorithm with the data structure of `TourTree` and counts its
operations in the unit-cost model, in which every distance query, every comparison, every
arithmetic operation, every call of the level oracle, and every visit or write of a list cell or
of a record costs `1`.

## The count

The implementation is written with computations of type `Counted β`, which return a value of
type `β` together with the number of unit operations that they perform. The primitive operations
`Counted.query` (a distance), `Counted.oracle` (a level), `Counted.test` (a comparison),
`Counted.cell` (the visit of a list cell) and `Counted.op` (an arithmetic operation, or the write
of a list cell or a record) cost `1` each.
Computations are sequenced by `Counted.bind`, which adds the counts; returning a value
(`Counted.ret`), pattern matching, and the bookkeeping of the scan cost nothing. Thus the count is
defined along the code.

## The operations

A request `x` is processed by `UnitState.update` in two passes over the tree, followed by the
pass `TourTree.write` that lists the new tour (`unitStep`):
* `TourTree.scan` visits every node `p` once (`ScanState.visit`). It queries `d(p, x)`; if the
  distance is `0`, then `x` is a copy of `p`. Otherwise `p` *proposes* the level `j` returned by
  the level oracle for `d(p, x)`, provided that `j ≤ b(p)` (`proposedLevel`), and the scan keeps
  the smallest proposal, made by the oldest node (`ScanState.beats`).
* A copy of `p` increments the number of copies stored at `p` (`TourTree.bump`). A new location
  becomes a leaf whose parent `c` is the node of the best proposal `j`: it gets the birth level
  `j - 1`, the side of the side rule (`TreeNode.sideOf`), and the next age, and it is inserted
  into the children list of `c` by a single scan (`TourTree.insertItem`) in the pass
  `TourTree.attach`.

The implementation is purely functional: the passes `TourTree.bump` and `TourTree.attach` rebuild
the whole tree, visiting every cell, in order to change the record or the children list of one
node. Every pass costs a bounded number of operations per unit of the size of the tree
(`TourTree.scan_ops`, `TourTree.bump_ops`, `TourTree.attach_ops`, `TourTree.write_ops`), and
`UnitState.update_ops` bounds a whole update. The values of the passes are described in terms of
the traversal `TourTree.labeled` (`TourTree.scan_val`, `TourTree.bump_labeled`,
`TourTree.mem_attach_leaf`, `TourTree.write_val`).
-/

@[expose] public section

namespace DeterministicInsertion

universe u v

/-- A computation that returns the value `val` and performs `ops` unit operations. -/
structure Counted (β : Type u) where
  val : β
  ops : ℕ

namespace Counted

variable {β : Type u} {γ : Type v}

/-- The value `a`, without any operation. -/
def ret (a : β) : Counted β := ⟨a, 0⟩

/-- Runs `m`, then `f` on the value of `m`; the operations add up. -/
def bind (m : Counted β) (f : β → Counted γ) : Counted γ :=
  ⟨(f m.val).val, m.ops + (f m.val).ops⟩

/-- One unit operation with result `a`: an arithmetic operation, or the write of a list cell or of
a record. -/
def op (a : β) : Counted β := ⟨a, 1⟩

-- The following lemmas are deliberately not proved by `rfl`: `simp` would then use them to rewrite
-- the proposition of a `test` without its `Decidable` instance.

@[simp] theorem val_ret (a : β) : (ret a).val = a := by simp only [ret]

@[simp] theorem ops_ret (a : β) : (ret a).ops = 0 := by simp only [ret]

@[simp] theorem val_bind (m : Counted β) (f : β → Counted γ) : (m.bind f).val = (f m.val).val := by
  simp only [bind]

@[simp] theorem ops_bind (m : Counted β) (f : β → Counted γ) :
    (m.bind f).ops = m.ops + (f m.val).ops := by simp only [bind]

@[simp] theorem val_op (a : β) : (op a).val = a := by simp only [op]

@[simp] theorem ops_op (a : β) : (op a).ops = 1 := by simp only [op]

@[simp] theorem val_ite (c : Prop) {_ : Decidable c} (a b : Counted β) :
    (if c then a else b).val = if c then a.val else b.val := by
  split <;> rfl

@[simp] theorem ops_ite (c : Prop) {_ : Decidable c} (a b : Counted β) :
    (if c then a else b).ops = if c then a.ops else b.ops := by
  split <;> rfl

end Counted

variable {α : Type*}

namespace Counted

/-- A comparison, or a test, at unit cost. -/
def test (p : Prop) [Decidable p] : Counted Bool := op (decide p)

/-- The visit of a list cell, at unit cost. -/
def cell : Counted Unit := op ()

/-- A call of the level oracle `lev` for the distance `d`, at unit cost. -/
def oracle (lev : ℝ → ℤ) (d : ℝ) : Counted ℤ := op (lev d)

@[simp] theorem val_test (p : Prop) {h : Decidable p} : (@test p h).val = @decide p h := by
  simp only [test, val_op]

@[simp] theorem ops_test (p : Prop) {h : Decidable p} : (@test p h).ops = 1 := by
  simp only [test, ops_op]

@[simp] theorem val_cell : cell.val = () := by simp only [cell, val_op]

@[simp] theorem ops_cell : cell.ops = 1 := by simp only [cell, ops_op]

@[simp] theorem val_oracle (lev : ℝ → ℤ) (d : ℝ) : (oracle lev d).val = lev d := by
  simp only [oracle, val_op]

@[simp] theorem ops_oracle (lev : ℝ → ℤ) (d : ℝ) : (oracle lev d).ops = 1 := by
  simp only [oracle, ops_op]

end Counted

open Counted

/-! ### The scan -/

/-- The state of the scan of the nodes for a new request: the age of a node at distance `0` from
the request, if one has been found, and the best proposal found so far, a level together with the
node that proposes it. -/
structure ScanState (α : Type*) where
  found : Option ℕ
  best : Option (ℤ × TreeNode α)

namespace ScanState

/-- The order of proposals: the proposal of the level `j` by a node of age `a` beats the best
proposal `best` so far if there is none, or if `(j, a)` is lexicographically smaller: a smaller
level, or the same level and an older node. -/
def Beats (j : ℤ) (a : ℕ) : Option (ℤ × TreeNode α) → Prop
  | none => True
  | some (k, m) => toLex (j, a) < toLex (k, m.age)

instance (j : ℤ) (a : ℕ) (best : Option (ℤ × TreeNode α)) : Decidable (Beats j a best) := by
  cases best with
  | none => exact isTrue trivial
  | some p => exact inferInstanceAs (Decidable (toLex (j, a) < toLex (p.1, p.2.age)))

/-- Decides `Beats j a best` with at most three comparisons. -/
def beats (j : ℤ) (a : ℕ) : Option (ℤ × TreeNode α) → Counted Bool
  | none => ret true
  | some (k, m) =>
    (test (j < k)).bind fun smaller =>
    if smaller then ret true else
    (test (j = k)).bind fun same =>
    if same then test (a < m.age) else ret false

/-- `beats` decides `Beats`. -/
theorem beats_val (j : ℤ) (a : ℕ) (best : Option (ℤ × TreeNode α)) :
    (beats j a best).val = decide (Beats j a best) := by
  cases best with
  | none => rfl
  | some p =>
    obtain ⟨k, m⟩ := p
    simp only [beats, Beats, val_bind, val_test, val_ite, val_ret, decide_eq_true_eq,
      Prod.Lex.toLex_lt_toLex]
    by_cases h₁ : j < k
    · simp [h₁]
    · by_cases h₂ : j = k
      · simp [h₂]
      · simp [h₁, h₂]

/-- `beats` makes at most three comparisons. -/
theorem beats_ops (j : ℤ) (a : ℕ) (best : Option (ℤ × TreeNode α)) : (beats j a best).ops ≤ 3 := by
  cases best with
  | none => simp [beats]
  | some p =>
    obtain ⟨k, m⟩ := p
    simp only [beats, ops_bind, ops_test, val_test, ops_ite, ops_ret, decide_eq_true_eq]
    split_ifs <;> simp

end ScanState

variable [MetricSpace α]

/-- A distance query, at unit cost. -/
noncomputable def Counted.query (a b : α) : Counted ℝ := op (dist a b)

@[simp] theorem Counted.val_query (a b : α) : (query a b).val = dist a b := by
  simp only [query, val_op]

@[simp] theorem Counted.ops_query (a b : α) : (query a b).ops = 1 := by
  simp only [query, ops_op]

/-- The level proposed by a node at `p`, with birth level `b`, for the request `x`: the level `j`
returned by the oracle for `d(p, x)`, provided that `d(p, x) ≠ 0` and `j ≤ b`. -/
noncomputable def proposedLevel (lev : ℝ → ℤ) (x p : α) (b : WithTop ℤ) : Option ℤ :=
  if dist p x = 0 then none
  else if ((lev (dist p x) : ℤ) : WithTop ℤ) ≤ b then some (lev (dist p x)) else none

namespace ScanState

/-- The work of the node `n` for the request `x` in the scan: one distance query and one test for
zero; for a positive distance `d`, one call of the oracle for the level `j` of `d`, one comparison
of `j` with the birth level of `n`, and, if `n` proposes `j`, the comparison of its proposal with
the best one so far. -/
noncomputable def visit (lev : ℝ → ℤ) (x : α) (acc : ScanState α) (n : TreeNode α) :
    Counted (ScanState α) :=
  (query n.point x).bind fun d =>
  (test (d = 0)).bind fun zero =>
  if zero then ret { acc with found := some n.age } else
  (oracle lev d).bind fun j =>
  (test ((j : WithTop ℤ) ≤ n.birth)).bind fun proposes =>
  if proposes then
    (beats j n.age acc.best).bind fun better =>
    if better then ret { acc with best := some (j, n) } else ret acc
  else ret acc

/-- A node at distance `0` from the request records its age. -/
theorem visit_found (lev : ℝ → ℤ) (x : α) (acc : ScanState α) (n : TreeNode α) :
    (visit lev x acc n).val.found = if dist n.point x = 0 then some n.age else acc.found := by
  simp only [visit, val_bind, val_query, val_test, val_ite, val_ret, val_oracle, beats_val,
    decide_eq_true_eq]
  split_ifs <;> rfl

/-- A node replaces the best proposal by its own proposal if that beats it. -/
theorem visit_best (lev : ℝ → ℤ) (x : α) (acc : ScanState α) (n : TreeNode α) :
    (visit lev x acc n).val.best = match proposedLevel lev x n.point n.birth with
      | none => acc.best
      | some j => if Beats j n.age acc.best then some (j, n) else acc.best := by
  simp only [visit, val_bind, val_query, val_test, val_ite, val_ret, decide_eq_true_eq,
    val_oracle, beats_val, proposedLevel]
  split_ifs <;> simp_all

/-- The work of a node costs at most `7` operations. -/
theorem visit_ops (lev : ℝ → ℤ) (x : α) (acc : ScanState α) (n : TreeNode α) :
    (visit lev x acc n).ops ≤ 7 := by
  have h := beats_ops (lev (dist n.point x)) n.age acc.best
  simp only [visit, ops_bind, ops_query, val_query, ops_test, val_test, ops_ite,
    ops_ret, ops_oracle, val_oracle, decide_eq_true_eq]
  split_ifs <;> omega

end ScanState

open ScanState

namespace TourTree

mutual
/-- The scan: every node of the tree, in traversal order, does its work for the request `x`
(`ScanState.visit`); every cell of a children list is visited once. -/
noncomputable def scan (lev : ℝ → ℤ) (x : α) : TourTree α → ScanState α → Counted (ScanState α)
  | node n items, acc => scanItems lev x n items acc

/-- The scan of the items of the children list of `n`. -/
noncomputable def scanItems (lev : ℝ → ℤ) (x : α) (n : TreeNode α) :
    List (Option (TourTree α)) → ScanState α → Counted (ScanState α)
  | [], acc => ret acc
  | none :: rest, acc =>
    cell.bind fun _ =>
    (visit lev x acc n).bind fun acc =>
    scanItems lev x n rest acc
  | some t :: rest, acc =>
    cell.bind fun _ =>
    (scan lev x t acc).bind fun acc =>
    scanItems lev x n rest acc
end

/-- The scan visits the nodes in the order of the traversal. -/
theorem scan_val (lev : ℝ → ℤ) (x : α) (t : TourTree α) (addr : List OrderToken)
    (acc : ScanState α) :
    (t.scan lev x acc).val =
      ((t.labeled addr).map Prod.fst).foldl (fun a n => (visit lev x a n).val) acc := by
  induction t using TourTree.induction generalizing addr acc with
  | node n items ih =>
    rw [scan, labeled_node]
    induction items generalizing acc with
    | nil => rfl
    | cons i rest ihr =>
      have ih' : ∀ t, some t ∈ rest → ∀ addr acc, (t.scan lev x acc).val =
          ((t.labeled addr).map Prod.fst).foldl (fun a n => (visit lev x a n).val) acc :=
        fun t ht => ih t (List.mem_cons_of_mem _ ht)
      cases i with
      | none =>
        simp only [scanItems, val_bind, List.flatMap_cons, block, List.map_append,
          List.foldl_append]
        exact ihr ih' _
      | some t =>
        simp only [scanItems, val_bind, List.flatMap_cons, block, List.map_append,
          List.foldl_append]
        rw [ih t List.mem_cons_self (addr ++ [t.root.code])]
        exact ihr ih' _

/-- The scan costs at most `8` operations per unit of size. -/
theorem scan_ops (lev : ℝ → ℤ) (x : α) (t : TourTree α) (acc : ScanState α) :
    (t.scan lev x acc).ops ≤ 8 * t.size := by
  induction t using TourTree.induction generalizing acc with
  | node n items ih =>
    rw [scan, size]
    suffices h : ∀ acc, (scanItems lev x n items acc).ops ≤ 8 * sizeItems items by
      have := h acc
      omega
    induction items with
    | nil => intro acc; simp [scanItems, sizeItems]
    | cons i rest ihr =>
      intro acc
      have ih' : ∀ t, some t ∈ rest → ∀ acc, (t.scan lev x acc).ops ≤ 8 * t.size :=
        fun t ht => ih t (List.mem_cons_of_mem _ ht)
      cases i with
      | none =>
        have h₁ := visit_ops lev x acc n
        have h₂ := ihr ih' (visit lev x acc n).val
        simp only [scanItems, ops_bind, ops_cell, sizeItems]
        omega
      | some t =>
        have h₁ := ih t List.mem_cons_self acc
        have h₂ := ihr ih' (t.scan lev x acc).val
        simp only [scanItems, ops_bind, ops_cell, sizeItems]
        omega

end TourTree

/-! ### The specification of the scan -/

namespace ScanState

/-- The scan of a list of nodes. -/
noncomputable def scanList (lev : ℝ → ℤ) (x : α) (l : List (TreeNode α)) (acc : ScanState α) :
    ScanState α :=
  l.foldl (fun a n => (visit lev x a n).val) acc

/-- The scan finds no copy exactly if no scanned node is at distance `0` from the request. -/
theorem scanList_found_none (lev : ℝ → ℤ) (x : α) (l : List (TreeNode α)) (acc : ScanState α) :
    (scanList lev x l acc).found = none ↔ acc.found = none ∧ ∀ n ∈ l, dist n.point x ≠ 0 := by
  induction l generalizing acc with
  | nil => simp [scanList]
  | cons n l ih =>
    simp only [scanList, List.foldl_cons] at ih ⊢
    rw [ih, visit_found, List.forall_mem_cons]
    by_cases h : dist n.point x = 0
    · rw [ite_eq_left h]
      exact iff_of_false (fun h' => by cases h'.1) fun h' => h'.2.1 h
    · rw [ite_eq_right h]
      exact ⟨fun h' => ⟨h'.1, h, h'.2⟩, fun h' => ⟨h'.1, h'.2.2⟩⟩

/-- A copy found by the scan is at distance `0` from a scanned node of the recorded age. -/
theorem scanList_found_some (lev : ℝ → ℤ) (x : α) (l : List (TreeNode α)) (acc : ScanState α)
    {a : ℕ} (h : (scanList lev x l acc).found = some a) :
    acc.found = some a ∨ ∃ n ∈ l, n.age = a ∧ dist n.point x = 0 := by
  induction l generalizing acc with
  | nil => exact Or.inl h
  | cons n l ih =>
    simp only [scanList, List.foldl_cons] at h ih
    rcases ih _ h with h' | ⟨m, hm, hma, hd⟩
    · rw [visit_found] at h'
      split_ifs at h' with hd
      · exact Or.inr ⟨n, List.mem_cons_self, Option.some.inj h', hd⟩
      · exact Or.inl h'
    · exact Or.inr ⟨m, List.mem_cons_of_mem _ hm, hma, hd⟩

/-- The visit of a node replaces the best proposal only by its own proposal, if that beats it. -/
theorem visit_best_cases (lev : ℝ → ℤ) (x : α) (acc : ScanState α) (n : TreeNode α) :
    (visit lev x acc n).val.best = acc.best ∨
      ∃ j, proposedLevel lev x n.point n.birth = some j ∧ Beats j n.age acc.best ∧
        (visit lev x acc n).val.best = some (j, n) := by
  rw [visit_best]
  cases proposedLevel lev x n.point n.birth with
  | none => exact Or.inl rfl
  | some j =>
    by_cases hb : Beats j n.age acc.best
    · exact Or.inr ⟨j, rfl, hb, by simp [hb]⟩
    · exact Or.inl (by simp [hb])

/-- The best proposal after the scan is the proposal of a scanned node. -/
theorem scanList_best_mem (lev : ℝ → ℤ) (x : α) (l : List (TreeNode α)) (acc : ScanState α) {j : ℤ}
    {c : TreeNode α} (h : (scanList lev x l acc).best = some (j, c)) :
    acc.best = some (j, c) ∨ c ∈ l ∧ proposedLevel lev x c.point c.birth = some j := by
  induction l generalizing acc with
  | nil => exact Or.inl h
  | cons n l ih =>
    simp only [scanList, List.foldl_cons] at h ih
    rcases ih _ h with h' | ⟨hc, hp⟩
    · rcases visit_best_cases lev x acc n with he | ⟨k, hk, -, he⟩
      · exact Or.inl (he ▸ h')
      · rw [he] at h'
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h')
        exact Or.inr ⟨List.mem_cons_self, hk⟩
    · exact Or.inr ⟨List.mem_cons_of_mem _ hc, hp⟩

/-- The best proposal never gets worse. -/
theorem scanList_best_le (lev : ℝ → ℤ) (x : α) (l : List (TreeNode α)) (acc : ScanState α) {k : ℤ}
    {m : TreeNode α} (h : acc.best = some (k, m)) :
    ∃ j c, (scanList lev x l acc).best = some (j, c) ∧ toLex (j, c.age) ≤ toLex (k, m.age) := by
  induction l generalizing acc k m with
  | nil => exact ⟨k, m, h, le_rfl⟩
  | cons n l ih =>
    simp only [scanList, List.foldl_cons] at ih ⊢
    rcases visit_best_cases lev x acc n with he | ⟨j, -, hb, he⟩
    · exact ih _ (he.trans h)
    · obtain ⟨j', c', h', hle⟩ := ih _ he
      rw [h, Beats] at hb
      exact ⟨j', c', h', hle.trans hb.le⟩

/-- After the scan, the best proposal is at least as good as every proposal of a scanned node. -/
theorem scanList_best_min (lev : ℝ → ℤ) (x : α) (l : List (TreeNode α)) (acc : ScanState α)
    {n : TreeNode α} (hn : n ∈ l) {k : ℤ} (hk : proposedLevel lev x n.point n.birth = some k) :
    ∃ j c, (scanList lev x l acc).best = some (j, c) ∧ toLex (j, c.age) ≤ toLex (k, n.age) := by
  induction l generalizing acc with
  | nil => exact absurd hn List.not_mem_nil
  | cons m l ih =>
    simp only [scanList, List.foldl_cons] at ih ⊢
    rcases List.mem_cons.mp hn with rfl | hn
    · have hv := visit_best lev x acc n
      rw [hk] at hv
      by_cases hb : Beats k n.age acc.best
      · simp only [hb, ↓reduceIte] at hv
        exact scanList_best_le lev x l _ hv
      · simp only [hb, ↓reduceIte] at hv
        cases hacc : acc.best with
        | none => simp [hacc, Beats] at hb
        | some p =>
          obtain ⟨k', m'⟩ := p
          rw [hacc, Beats, not_lt] at hb
          obtain ⟨j, c, h, hle⟩ := scanList_best_le lev x l _ (hv.trans hacc)
          exact ⟨j, c, h, hle.trans hb⟩
    · exact ih _ hn

end ScanState

/-! ### Repeated requests -/

/-- The record `n` with one more copy if its age is `a`. -/
def TreeNode.bumpIf (a : ℕ) (n : TreeNode α) : TreeNode α :=
  if n.age = a then { n with copies := n.copies + 1 } else n

omit [MetricSpace α] in
@[simp] theorem TreeNode.bumpIf_code (a : ℕ) (n : TreeNode α) : (n.bumpIf a).code = n.code := by
  unfold TreeNode.bumpIf; split_ifs <;> rfl

omit [MetricSpace α] in
@[simp] theorem TreeNode.bumpIf_entry (a : ℕ) (n : TreeNode α) (addr : List OrderToken) :
    (n.bumpIf a).entry addr = n.entry addr := by
  unfold TreeNode.bumpIf; split_ifs <;> rfl

omit [MetricSpace α] in
@[simp] theorem TreeNode.bumpIf_age (a : ℕ) (n : TreeNode α) : (n.bumpIf a).age = n.age := by
  unfold TreeNode.bumpIf; split_ifs <;> rfl

omit [MetricSpace α] in
@[simp] theorem TreeNode.bumpIf_point (a : ℕ) (n : TreeNode α) :
    (n.bumpIf a).point = n.point := by
  unfold TreeNode.bumpIf; split_ifs <;> rfl

namespace TourTree

omit [MetricSpace α]

mutual
/-- Adds one copy to the node of age `a`. The tree is rebuilt: every cell is visited and written
again, and every node compares its age with `a` and is written again. -/
def bump (a : ℕ) : TourTree α → Counted (TourTree α)
  | node n items =>
    (bumpItems a items).bind fun items =>
    (test (n.age = a)).bind fun hit =>
    if hit then
      (op (n.copies + 1)).bind fun k =>
      op (node { n with copies := k } items)
    else op (node n items)

/-- `bump` on the items of a children list. -/
def bumpItems (a : ℕ) : List (Option (TourTree α)) → Counted (List (Option (TourTree α)))
  | [] => ret []
  | none :: rest =>
    cell.bind fun _ =>
    (bumpItems a rest).bind fun rest =>
    op (none :: rest)
  | some t :: rest =>
    cell.bind fun _ =>
    (bump a t).bind fun t =>
    (bumpItems a rest).bind fun rest =>
    op (some t :: rest)
end

/-- `bumpItems` bumps the children. -/
theorem bumpItems_val (a : ℕ) (items : List (Option (TourTree α))) :
    (bumpItems a items).val = items.map (Option.map fun t => (t.bump a).val) := by
  induction items with
  | nil => rfl
  | cons i rest ih => cases i <;> simp [bumpItems, ih]

/-- `bump` bumps the record of the root, if its age is `a`, and the children. -/
theorem bump_val (a : ℕ) (n : TreeNode α) (items : List (Option (TourTree α))) :
    ((node n items).bump a).val =
      node (n.bumpIf a) (items.map (Option.map fun t => (t.bump a).val)) := by
  simp only [bump, val_bind, val_test, val_ite, val_op, decide_eq_true_eq, bumpItems_val,
    TreeNode.bumpIf]
  split_ifs <;> rfl

/-- Bumping changes the record of the root only by its number of copies. -/
theorem bump_root (a : ℕ) (t : TourTree α) : (t.bump a).val.root = t.root.bumpIf a := by
  cases t
  rw [bump_val]
  rfl

/-- Bumping changes only the record of the node of age `a`. -/
theorem bump_labeled (a : ℕ) (t : TourTree α) (addr : List OrderToken) :
    (t.bump a).val.labeled addr = (t.labeled addr).map fun q => (q.1.bumpIf a, q.2) := by
  induction t using TourTree.induction generalizing addr with
  | node n items ih =>
    rw [bump_val, labeled_node, labeled_node, List.flatMap_map, List.map_flatMap]
    apply List.flatMap_congr
    intro i hi
    cases i with
    | none => rfl
    | some t =>
      simp only [Option.map_some, block, bump_root, TreeNode.bumpIf_code]
      exact ih t hi _

/-- Bumping keeps the children lists increasing, since the codes do not change. -/
theorem wf_bump {t : TourTree α} (ht : t.WF) (a : ℕ) : (t.bump a).val.WF := by
  induction ht with
  | @node n items hsorted hself _ ih =>
    rw [bump_val]
    have hcode : ∀ i : Option (TourTree α),
        itemCode (Option.map (fun t => (t.bump a).val) i) = itemCode i := by
      intro i; cases i <;> simp [bump_root]
    refine WF.node ?_ ?_ ?_
    · exact List.pairwise_map.mpr (hsorted.imp fun h => by rwa [hcode, hcode])
    · exact List.mem_map.mpr ⟨none, hself, rfl⟩
    · intro t ht
      obtain ⟨i, hi, he⟩ := List.mem_map.mp ht
      cases i with
      | none => cases he
      | some t' =>
        cases Option.some.inj he
        exact ih t' hi

/-- Bumping costs at most `3` operations per unit of size. -/
theorem bump_ops (a : ℕ) (t : TourTree α) : (t.bump a).ops ≤ 3 * t.size := by
  induction t using TourTree.induction with
  | node n items ih =>
    have hitems : (bumpItems a items).ops ≤ 3 * sizeItems items := by
      clear n
      induction items with
      | nil => simp [bumpItems, sizeItems]
      | cons i rest ihr =>
        have ih' : ∀ t, some t ∈ rest → (t.bump a).ops ≤ 3 * t.size :=
          fun t ht => ih t (List.mem_cons_of_mem _ ht)
        cases i with
        | none =>
          have := ihr ih'
          simp only [bumpItems, ops_bind, ops_cell, ops_op, sizeItems]
          omega
        | some t =>
          have h₁ := ih t List.mem_cons_self
          have := ihr ih'
          simp only [bumpItems, ops_bind, ops_cell, ops_op, sizeItems]
          omega
    simp only [bump, size, ops_bind, ops_test, val_test, ops_ite, ops_op, val_op,
      decide_eq_true_eq]
    split_ifs <;> omega

end TourTree

/-! ### Insertion of a new node -/

omit [MetricSpace α] in
/-- The code of an item, computed from the record of the child (one negation for a child on the
left), at unit cost. -/
def TourTree.codeOf (i : Option (TourTree α)) : Counted OrderToken := op (TourTree.itemCode i)

/-- The lexicographic comparison of two codes `(s, j, a)` and `(s', j', a')`, with at most five
comparisons of their components. -/
def TourTree.lessCode (k k' : OrderToken) : Counted Bool :=
  (test ((ofLex k).1 < (ofLex k').1)).bind fun b₁ =>
  if b₁ then ret true else
  (test ((ofLex k).1 = (ofLex k').1)).bind fun b₂ =>
  if b₂ then
    (test ((ofLex (ofLex k).2).1 < (ofLex (ofLex k').2).1)).bind fun b₃ =>
    if b₃ then ret true else
    (test ((ofLex (ofLex k).2).1 = (ofLex (ofLex k').2).1)).bind fun b₄ =>
    if b₄ then test ((ofLex (ofLex k).2).2 < (ofLex (ofLex k').2).2) else ret false
  else ret false

/-- `lessCode` decides the order of codes. -/
theorem TourTree.lessCode_val (k k' : OrderToken) : (lessCode k k').val = decide (k < k') := by
  have h : k < k' ↔ (ofLex k).1 < (ofLex k').1 ∨ (ofLex k).1 = (ofLex k').1 ∧
      ((ofLex (ofLex k).2).1 < (ofLex (ofLex k').2).1 ∨
        (ofLex (ofLex k).2).1 = (ofLex (ofLex k').2).1 ∧
          (ofLex (ofLex k).2).2 < (ofLex (ofLex k').2).2) := by
    rw [Prod.Lex.lt_iff, Prod.Lex.lt_iff]
  simp only [lessCode, val_bind, val_test, val_ite, val_ret, decide_eq_true_eq]
  by_cases h₁ : (ofLex k).1 < (ofLex k').1
  · simp [h₁, h]
  · by_cases h₂ : (ofLex k).1 = (ofLex k').1
    · by_cases h₃ : (ofLex (ofLex k).2).1 < (ofLex (ofLex k').2).1
      · simp [h₂, h₃, h]
      · by_cases h₄ : (ofLex (ofLex k).2).1 = (ofLex (ofLex k').2).1
        · simp [h₂, h₄, h]
        · simp [h₂, h₃, h₄, h]
    · simp [h₁, h₂, h]

/-- `lessCode` makes at most five comparisons. -/
theorem TourTree.lessCode_ops (k k' : OrderToken) : (lessCode k k').ops ≤ 5 := by
  simp only [lessCode, ops_bind, ops_test, val_test, ops_ite, ops_ret, decide_eq_true_eq]
  split_ifs <;> simp

omit [MetricSpace α] in
/-- The order of the items of a children list: by their codes. -/
def TourTree.CodeLT (i j : Option (TourTree α)) : Prop := TourTree.itemCode i < TourTree.itemCode j

omit [MetricSpace α] in
instance : DecidableRel (TourTree.CodeLT (α := α)) := fun i j =>
  inferInstanceAs (Decidable (TourTree.itemCode i < TourTree.itemCode j))

omit [MetricSpace α] in
/-- Inserts the item `i` with code `k` into a children list by a single scan: `i` is placed before
the first item with a larger code. Every visited cell is visited, its code is computed and
compared with `k`, and it is written again. -/
def TourTree.insertItem (i : Option (TourTree α)) (k : OrderToken) :
    List (Option (TourTree α)) → Counted (List (Option (TourTree α)))
  | [] => op [i]
  | j :: rest =>
    cell.bind fun _ =>
    (codeOf j).bind fun kj =>
    (lessCode k kj).bind fun before =>
    if before then op (i :: j :: rest) else
    (insertItem i k rest).bind fun rest =>
    op (j :: rest)

omit [MetricSpace α] in
/-- The single scan is the ordered insertion by codes. -/
theorem TourTree.insertItem_val (i : Option (TourTree α)) (l : List (Option (TourTree α))) :
    (insertItem i (TourTree.itemCode i) l).val = l.orderedInsert CodeLT i := by
  induction l with
  | nil => simp [insertItem]
  | cons j rest ih =>
    simp only [insertItem, val_bind, codeOf, val_op, lessCode_val, val_ite, decide_eq_true_eq,
      List.orderedInsert_cons, CodeLT, ih]
    split_ifs with h <;> simp [h]

omit [MetricSpace α] in
/-- The single scan costs at most `8` operations per cell of the list, plus `1`. -/
theorem TourTree.insertItem_ops (i : Option (TourTree α)) (k : OrderToken)
    (l : List (Option (TourTree α))) : (insertItem i k l).ops ≤ 8 * l.length + 1 := by
  induction l with
  | nil => simp [insertItem]
  | cons j rest ih =>
    have h := lessCode_ops k (TourTree.itemCode j)
    simp only [insertItem, ops_bind, ops_cell, codeOf, ops_op, val_op, ops_ite, List.length_cons]
    split_ifs <;> omega

namespace TourTree

omit [MetricSpace α]

mutual
/-- Inserts the tree `leaf` into the children list of the node of age `a`. The tree is rebuilt:
every cell is visited and written again, every node compares its age with `a` and is written
again, and the node of age `a` inserts `leaf` into its list by a single scan (`insertItem`). -/
def attach (a : ℕ) (leaf : TourTree α) : TourTree α → Counted (TourTree α)
  | node n items =>
    (attachItems a leaf items).bind fun items =>
    (test (n.age = a)).bind fun hit =>
    if hit then
      (codeOf (some leaf)).bind fun k =>
      (insertItem (some leaf) k items).bind fun items =>
      op (node n items)
    else op (node n items)

/-- `attach` on the items of a children list. -/
def attachItems (a : ℕ) (leaf : TourTree α) :
    List (Option (TourTree α)) → Counted (List (Option (TourTree α)))
  | [] => ret []
  | none :: rest =>
    cell.bind fun _ =>
    (attachItems a leaf rest).bind fun rest =>
    op (none :: rest)
  | some t :: rest =>
    cell.bind fun _ =>
    (attach a leaf t).bind fun t =>
    (attachItems a leaf rest).bind fun rest =>
    op (some t :: rest)
end

/-- `attachItems` attaches below the children. -/
theorem attachItems_val (a : ℕ) (leaf : TourTree α) (items : List (Option (TourTree α))) :
    (attachItems a leaf items).val = items.map (Option.map fun t => (attach a leaf t).val) := by
  induction items with
  | nil => rfl
  | cons i rest ih => cases i <;> simp [attachItems, ih]

/-- `attach` inserts `leaf` into the children list of the root if its age is `a`, after
attaching below the children. -/
theorem attach_val (a : ℕ) (leaf : TourTree α) (n : TreeNode α)
    (items : List (Option (TourTree α))) :
    (attach a leaf (node n items)).val =
      node n (if n.age = a then
          (items.map (Option.map fun t => (attach a leaf t).val)).orderedInsert CodeLT (some leaf)
        else items.map (Option.map fun t => (attach a leaf t).val)) := by
  simp only [attach, val_bind, val_test, val_ite, val_op, decide_eq_true_eq, attachItems_val,
    codeOf, insertItem_val]
  split_ifs <;> rfl

/-- Attaching does not change the record of the root. -/
theorem attach_root (a : ℕ) (leaf : TourTree α) (t : TourTree α) :
    (attach a leaf t).val.root = t.root := by
  cases t
  rw [attach_val]
  rfl

/-- The traversal of a child is part of the traversal of its parent. -/
theorem labeled_subset_of_child {n : TreeNode α} {items : List (Option (TourTree α))}
    {t : TourTree α} (ht : some t ∈ items) (addr : List OrderToken) :
    t.labeled (addr ++ [t.root.code]) ⊆ (node n items).labeled addr := by
  intro q hq
  rw [labeled_node, List.mem_flatMap]
  exact ⟨some t, ht, hq⟩

/-- The nodes visited by the traversal of a node: the node itself and the nodes of its children. -/
theorem mem_labeled_node {n : TreeNode α} {items : List (Option (TourTree α))}
    (hself : none ∈ items) (addr : List OrderToken) (p : TreeNode α × List OrderToken) :
    p ∈ (node n items).labeled addr ↔
      p = (n, addr) ∨ ∃ t, some t ∈ items ∧ p ∈ t.labeled (addr ++ [t.root.code]) := by
  rw [labeled_node, List.mem_flatMap]
  constructor
  · rintro ⟨i, hi, hp⟩
    cases i with
    | none => exact Or.inl (List.mem_singleton.mp hp)
    | some t => exact Or.inr ⟨t, hi, hp⟩
  · rintro (rfl | ⟨t, hi, hp⟩)
    · exact ⟨none, hself, List.mem_singleton_self _⟩
    · exact ⟨some t, hi, hp⟩

/-- The nodes of the tree after `attach a leaf` are the old nodes and, for every node `p` of age
`a`, the nodes of `leaf` below `p`. -/
theorem mem_attach_labeled (a : ℕ) (leaf : TourTree α) {t : TourTree α} (ht : t.WF)
    (addr : List OrderToken) (q : TreeNode α × List OrderToken) :
    q ∈ (attach a leaf t).val.labeled addr ↔ q ∈ t.labeled addr ∨
      ∃ p ∈ t.labeled addr, p.1.age = a ∧ q ∈ leaf.labeled (p.2 ++ [leaf.root.code]) := by
  induction ht generalizing addr with
  | @node n items _ hself _ ih =>
    have hmap : q ∈ (items.map (Option.map fun t => (attach a leaf t).val)).flatMap (block addr n) ↔
        q ∈ items.flatMap (block addr n) ∨ ∃ t, some t ∈ items ∧
          ∃ p ∈ t.labeled (addr ++ [t.root.code]), p.1.age = a ∧
            q ∈ leaf.labeled (p.2 ++ [leaf.root.code]) := by
      simp only [List.flatMap_map, List.mem_flatMap]
      constructor
      · rintro ⟨i, hi, hq⟩
        cases i with
        | none => exact Or.inl ⟨none, hi, hq⟩
        | some t =>
          simp only [Option.map_some, block, attach_root] at hq
          rcases (ih t hi _).mp hq with hq | hq
          · exact Or.inl ⟨some t, hi, hq⟩
          · exact Or.inr ⟨t, hi, hq⟩
      · rintro (⟨i, hi, hq⟩ | ⟨t, hi, hq⟩)
        · refine ⟨i, hi, ?_⟩
          cases i with
          | none => exact hq
          | some t =>
            simp only [Option.map_some, block, attach_root]
            exact (ih t hi _).mpr (Or.inl hq)
        · refine ⟨some t, hi, ?_⟩
          simp only [Option.map_some, block, attach_root]
          exact (ih t hi _).mpr (Or.inr hq)
    have hold := mem_labeled_node (n := n) hself addr
    rw [attach_val, labeled_node]
    split_ifs with ha
    · rw [((List.perm_orderedInsert CodeLT _ _).flatMap_right _).mem_iff, List.flatMap_cons,
        List.mem_append, hmap]
      simp only [block]
      constructor
      · rintro (hq | hq | ⟨t, hi, p, hp, hpa, hq⟩)
        · exact Or.inr ⟨(n, addr), (hold _).mpr (Or.inl rfl), ha, hq⟩
        · rw [labeled_node]
          exact Or.inl hq
        · exact Or.inr ⟨p, (hold _).mpr (Or.inr ⟨t, hi, hp⟩), hpa, hq⟩
      · rintro (hq | ⟨p, hp, hpa, hq⟩)
        · rw [labeled_node] at hq
          exact Or.inr (Or.inl hq)
        · rcases (hold p).mp hp with rfl | ⟨t, hi, hp⟩
          · exact Or.inl hq
          · exact Or.inr (Or.inr ⟨t, hi, p, hp, hpa, hq⟩)
    · rw [hmap]
      constructor
      · rintro (hq | ⟨t, hi, p, hp, hpa, hq⟩)
        · rw [labeled_node]
          exact Or.inl hq
        · exact Or.inr ⟨p, (hold _).mpr (Or.inr ⟨t, hi, hp⟩), hpa, hq⟩
      · rintro (hq | ⟨p, hp, hpa, hq⟩)
        · rw [labeled_node] at hq
          exact Or.inl hq
        · rcases (hold p).mp hp with rfl | ⟨t, hi, hp⟩
          · exact absurd hpa ha
          · exact Or.inr ⟨t, hi, p, hp, hpa, hq⟩

/-- Attaching a leaf `m` below the node of age `a`, when all nodes of age `a` have the address
`addr` and there is such a node, adds exactly the node `m`, with the address of its parent
followed by its code. -/
theorem mem_attach_leaf {t : TourTree α} (ht : t.WF) {a : ℕ} {addr : List OrderToken}
    (hc : ∃ c, (c, addr) ∈ t.labeled [] ∧ c.age = a)
    (huniq : ∀ p ∈ t.labeled [], p.1.age = a → p.2 = addr) (m : TreeNode α)
    (q : TreeNode α × List OrderToken) :
    q ∈ (attach a (node m [none]) t).val.labeled [] ↔
      q ∈ t.labeled [] ∨ q = (m, addr ++ [m.code]) := by
  rw [mem_attach_labeled _ _ ht]
  simp only [root_node, labeled_leaf, List.mem_singleton]
  constructor
  · rintro (hq | ⟨p, hp, hpa, rfl⟩)
    · exact Or.inl hq
    · exact Or.inr (by rw [huniq p hp hpa])
  · rintro (hq | rfl)
    · exact Or.inl hq
    · obtain ⟨c, hc, hca⟩ := hc
      exact Or.inr ⟨(c, addr), hc, hca, rfl⟩

/-- Inserting an item with a code that differs from the codes of all items into a strictly
increasing children list keeps it strictly increasing. -/
theorem pairwise_orderedInsert {l : List (Option (TourTree α))} (h : l.Pairwise CodeLT)
    {i : Option (TourTree α)} (hne : ∀ j ∈ l, itemCode i ≠ itemCode j) :
    (l.orderedInsert CodeLT i).Pairwise CodeLT := by
  induction l with
  | nil => simp
  | cons j l ihl =>
    obtain ⟨hj, hl⟩ := List.pairwise_cons.mp h
    rw [List.orderedInsert_cons]
    split_ifs with hlt
    · refine List.pairwise_cons.mpr ⟨fun k hk => ?_, h⟩
      rcases List.mem_cons.mp hk with rfl | hk
      · exact hlt
      · exact lt_trans hlt (hj _ hk)
    · refine List.pairwise_cons.mpr
        ⟨fun k hk => ?_, ihl hl fun k hk => hne k (List.mem_cons_of_mem _ hk)⟩
      rcases (List.mem_orderedInsert CodeLT).mp hk with rfl | hk
      · exact lt_of_le_of_ne (le_of_not_gt hlt) (hne j List.mem_cons_self).symm
      · exact hj k hk

/-- Inserting a tree whose root has a code different from the end letter and from the codes of
all nodes of the tree keeps the children lists increasing. -/
theorem wf_attach {t : TourTree α} (ht : t.WF) (a : ℕ) {leaf : TourTree α} (hleaf : leaf.WF)
    (hcode : leaf.root.code ≠ terminalToken) (addr : List OrderToken)
    (hfresh : ∀ p ∈ t.labeled addr, p.1.code ≠ leaf.root.code) : (attach a leaf t).val.WF := by
  induction ht generalizing addr with
  | @node n items hsorted hself hchildren ih =>
    rw [attach_val]
    have hc : ∀ i : Option (TourTree α),
        itemCode (Option.map (fun t => (attach a leaf t).val) i) = itemCode i := by
      intro i; cases i <;> simp [attach_root]
    have hsorted' : (items.map (Option.map fun t => (attach a leaf t).val)).Pairwise CodeLT :=
      List.pairwise_map.mpr (hsorted.imp fun h => by simp only [CodeLT, hc]; exact h)
    have hself' : none ∈ items.map (Option.map fun t => (attach a leaf t).val) :=
      List.mem_map.mpr ⟨none, hself, rfl⟩
    have hchildren' : ∀ t, some t ∈ items.map (Option.map fun t => (attach a leaf t).val) →
        t.WF := by
      intro t ht
      obtain ⟨i, hi, he⟩ := List.mem_map.mp ht
      cases i with
      | none => cases he
      | some t' =>
        cases Option.some.inj he
        exact ih t' hi (addr ++ [t'.root.code]) fun p hp =>
          hfresh p (labeled_subset_of_child hi addr hp)
    split_ifs
    · refine WF.node ?_ ?_ ?_
      · apply pairwise_orderedInsert hsorted'
        intro j hj
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hj
        rw [hc]
        cases i with
        | none => exact hcode
        | some t' =>
          have hroot := (hchildren t' hi).root_mem (addr ++ [t'.root.code])
          exact fun h => hfresh _ (labeled_subset_of_child hi addr hroot) h.symm
      · exact (List.mem_orderedInsert CodeLT).mpr (Or.inr hself')
      · intro t ht
        rcases (List.mem_orderedInsert CodeLT).mp ht with h | h
        · cases Option.some.inj h
          exact hleaf
        · exact hchildren' t h
    · exact WF.node hsorted' hself' hchildren'

/-- Attaching costs at most `10` operations per unit of size: two per cell, and for every node one
comparison, one write, and, for the node of age `a`, one code and the insertion. -/
theorem attach_ops (a : ℕ) (leaf : TourTree α) (t : TourTree α) :
    (attach a leaf t).ops ≤ 10 * t.size := by
  have hlen : ∀ l : List (Option (TourTree α)), l.length ≤ sizeItems l := by
    intro l
    induction l with
    | nil => simp [sizeItems]
    | cons i rest ihl => cases i <;> simp [sizeItems] <;> omega
  induction t using TourTree.induction with
  | node n items ih =>
    have hitems : (attachItems a leaf items).ops + 8 * items.length ≤ 10 * sizeItems items := by
      clear n
      induction items with
      | nil => simp [attachItems]
      | cons i rest ihr =>
        have ih' : ∀ t, some t ∈ rest → (attach a leaf t).ops ≤ 10 * t.size :=
          fun t ht => ih t (List.mem_cons_of_mem _ ht)
        have := ihr ih'
        cases i with
        | none =>
          simp only [attachItems, ops_bind, ops_cell, ops_op, sizeItems,
            List.length_cons]
          omega
        | some t =>
          have h₁ := ih t List.mem_cons_self
          simp only [attachItems, ops_bind, ops_cell, ops_op, sizeItems,
            List.length_cons]
          omega
    have hins := insertItem_ops (some leaf) (itemCode (some leaf))
      (attachItems a leaf items).val
    have hl : (attachItems a leaf items).val.length = items.length := by
      rw [attachItems_val, List.length_map]
    simp only [attach, size, ops_bind, ops_test, val_test, ops_ite, ops_op, val_op,
      decide_eq_true_eq, codeOf]
    split_ifs <;> omega

end TourTree

/-! ### Listing the tour -/

omit [MetricSpace α] in
/-- Writes `k` copies of `p` in front of the list `acc`, one cell each. -/
def TourTree.writeCopies (p : α) : ℕ → List α → Counted (List α)
  | 0, acc => ret acc
  | k + 1, acc => (writeCopies p k acc).bind fun acc => op (p :: acc)

omit [MetricSpace α] in
/-- `writeCopies` writes `k` copies. -/
theorem TourTree.writeCopies_val (p : α) (k : ℕ) (acc : List α) :
    (writeCopies p k acc).val = List.replicate k p ++ acc := by
  induction k with
  | zero => rfl
  | succ k ih => simp [writeCopies, ih, List.replicate_succ]

omit [MetricSpace α] in
/-- `writeCopies` costs one operation per copy. -/
theorem TourTree.writeCopies_ops (p : α) (k : ℕ) (acc : List α) :
    (writeCopies p k acc).ops = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [writeCopies, ih]

namespace TourTree

omit [MetricSpace α]

mutual
/-- Lists the tour in front of the list `acc`: the depth-first traversal that follows the
children lists, writing the copies of every node when it reaches the item of the node itself.
The items of a list are processed from the last to the first, so that every cell of the tour is
written once. -/
def write : TourTree α → List α → Counted (List α)
  | node n items, acc => writeItems n items acc

/-- `write` on the items of the children list of `n`. -/
def writeItems (n : TreeNode α) : List (Option (TourTree α)) → List α → Counted (List α)
  | [], acc => ret acc
  | none :: rest, acc =>
    cell.bind fun _ =>
    (writeItems n rest acc).bind fun acc =>
    writeCopies n.point n.copies acc
  | some t :: rest, acc =>
    cell.bind fun _ =>
    (writeItems n rest acc).bind fun acc =>
    write t acc
end

/-- The traversal writes the copies of the nodes in traversal order. -/
theorem write_val (t : TourTree α) (addr : List OrderToken) (acc : List α) :
    (t.write acc).val =
      (t.labeled addr).flatMap (fun q => List.replicate q.1.copies q.1.point) ++ acc := by
  induction t using TourTree.induction generalizing addr acc with
  | node n items ih =>
    rw [write, labeled_node]
    induction items generalizing acc with
    | nil => rfl
    | cons i rest ihr =>
      have ih' : ∀ t, some t ∈ rest → ∀ addr acc, (t.write acc).val =
          (t.labeled addr).flatMap (fun q => List.replicate q.1.copies q.1.point) ++ acc :=
        fun t ht => ih t (List.mem_cons_of_mem _ ht)
      cases i with
      | none =>
        simp only [writeItems, val_bind, writeCopies_val, ihr ih', List.flatMap_cons, block,
          List.singleton_append, List.append_assoc]
      | some t =>
        simp only [writeItems, val_bind, ihr ih', ih t List.mem_cons_self (addr ++ [t.root.code]),
          List.flatMap_cons, block, List.flatMap_append, List.append_assoc]

/-- The traversal costs one operation per cell of a children list and one per cell of the
tour. -/
theorem write_ops (t : TourTree α) (addr : List OrderToken) (acc : List α) :
    (t.write acc).ops ≤ t.size + ((t.labeled addr).map fun q => q.1.copies).sum := by
  induction t using TourTree.induction generalizing addr acc with
  | node n items ih =>
    rw [write, labeled_node, size]
    suffices h : ∀ acc, (writeItems n items acc).ops ≤
        sizeItems items + ((items.flatMap (block addr n)).map fun q => q.1.copies).sum by
      have := h acc
      omega
    induction items with
    | nil => intro acc; simp [writeItems, sizeItems]
    | cons i rest ihr =>
      intro acc
      have ih' : ∀ t, some t ∈ rest → ∀ addr acc,
          (t.write acc).ops ≤ t.size + ((t.labeled addr).map fun q => q.1.copies).sum :=
        fun t ht => ih t (List.mem_cons_of_mem _ ht)
      have h₂ := ihr ih' acc
      cases i with
      | none =>
        simp only [writeItems, ops_bind, ops_cell, writeCopies_ops, sizeItems,
          List.flatMap_cons, block, List.map_append, List.sum_append, List.map_singleton,
          List.sum_singleton]
        omega
      | some t =>
        have h₁ := ih t List.mem_cons_self (addr ++ [t.root.code]) (writeItems n rest acc).val
        simp only [writeItems, ops_bind, ops_cell, sizeItems, List.flatMap_cons, block,
          List.map_append, List.sum_append]
        omega

end TourTree

/-! ### The state and one step -/

/-- The state of the implementation: the tree and its number of nodes. -/
structure UnitState (α : Type*) where
  tree : TourTree α
  size : ℕ

/-- The side of a new child of `c` at `x`: `Right` (`true`) if `c` is the root; otherwise the side
rule, with two distance queries, one comparison, and possibly one negation. -/
noncomputable def TreeNode.sideOf (c : TreeNode α) (x : α) : Counted Bool :=
  match c.parent with
  | none => ret true
  | some (a, _) =>
    (query a c.point).bind fun dac =>
    (query a x).bind fun dax =>
    (test (dac ≤ dax)).bind fun same =>
    if same then ret c.right else op (!c.right)

/-- The side rule costs at most `4` operations. -/
theorem TreeNode.sideOf_ops (c : TreeNode α) (x : α) : (c.sideOf x).ops ≤ 4 := by
  unfold TreeNode.sideOf
  split
  · simp
  · simp only [ops_bind, ops_query, val_query, ops_test, val_test, ops_ite, ops_ret, ops_op,
      decide_eq_true_eq]
    split_ifs <;> simp

/-- The update for a request `x`: the scan; then, for a copy of an earlier request, one more copy
at its node, and otherwise a new leaf below the node `c` of the best proposal `j`, with birth
level `j - 1`, the side of the side rule, and the next age. -/
noncomputable def UnitState.update (lev : ℝ → ℤ) (T : UnitState α) (x : α) :
    Counted (UnitState α) :=
  (T.tree.scan lev x ⟨none, none⟩).bind fun r =>
  match r.found, r.best with
  | some a, _ => (T.tree.bump a).bind fun t => ret ⟨t, T.size⟩
  | none, none => ret T
  | none, some (j, c) =>
    (c.sideOf x).bind fun right =>
    (op (j - 1)).bind fun b =>
    (op [none]).bind fun items =>
    (op (TourTree.node ⟨x, T.size, b, some (c.point, c.age), right, 1⟩ items)).bind fun leaf =>
    (TourTree.attach c.age leaf T.tree).bind fun t =>
    (op (T.size + 1)).bind fun k =>
    ret ⟨t, k⟩

/-- An update costs at most `18` operations per unit of size of the tree, plus `8`. -/
theorem UnitState.update_ops (lev : ℝ → ℤ) (T : UnitState α) (x : α) :
    (T.update lev x).ops ≤ 18 * T.tree.size + 8 := by
  have hscan := TourTree.scan_ops lev x T.tree ⟨none, none⟩
  unfold UnitState.update
  rw [ops_bind]
  generalize (T.tree.scan lev x ⟨none, none⟩).val = r
  obtain ⟨found, best⟩ := r
  cases found with
  | some a =>
    have := TourTree.bump_ops a T.tree
    simp only [ops_bind, ops_ret]
    omega
  | none =>
    cases best with
    | none => simp only [ops_ret]; omega
    | some p =>
      obtain ⟨j, c⟩ := p
      have h₁ := TreeNode.sideOf_ops c x
      have h₂ := TourTree.attach_ops c.age
        (TourTree.node ⟨x, T.size, (j - 1 : ℤ), some (c.point, c.age), (c.sideOf x).val, 1⟩ [none])
        T.tree
      simp only [ops_bind, ops_op, val_op, ops_ret]
      omega

/-- One step: the update for the request `x` (for the first request, the creation of the root),
followed by the traversal that lists the new tour. Returns the new state and the tour. -/
noncomputable def unitStep (lev : ℝ → ℤ) :
    Option (UnitState α) → α → Counted (UnitState α × List α)
  | none, x =>
    (op [none]).bind fun items =>
    (op (TourTree.node ⟨x, 0, ⊤, none, true, 1⟩ items)).bind fun tree =>
    (tree.write []).bind fun tour =>
    ret (⟨tree, 1⟩, tour)
  | some T, x =>
    (T.update lev x).bind fun T =>
    (T.tree.write []).bind fun tour =>
    ret (T, tour)

/-- The implementation run on the requests `xs`: the final state, and the tour listed by the last
step (empty if there is no request). -/
noncomputable def unitRun (lev : ℝ → ℤ) (xs : List α) : Option (UnitState α) × List α :=
  xs.foldl (fun r x => (some (unitStep lev r.1 x).val.1, (unitStep lev r.1 x).val.2)) (none, [])

/-- The tour of the implementation after the requests `xs`. -/
noncomputable def unitTour (lev : ℝ → ℤ) (xs : List α) : List α := (unitRun lev xs).2

/-- The number of operations of the step that processes the request `xs[i]`, in the state reached
after the requests before it. -/
noncomputable def unitOps (lev : ℝ → ℤ) (xs : List α) (i : Fin xs.length) : ℕ :=
  (unitStep lev (unitRun lev (xs.take i)).1 xs[i]).ops

/-- The number of operations of the implementation on the requests `xs`. -/
noncomputable def unitWork (lev : ℝ → ℤ) (xs : List α) : ℕ :=
  ∑ i : Fin xs.length, unitOps lev xs i

end DeterministicInsertion
