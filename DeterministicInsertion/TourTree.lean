module

public import DeterministicInsertion.Online

/-!
# Children lists in tour order

This file describes the data structure of the unit-cost implementation (`UnitCost`) and proves
that it lists the nodes in the tour order of the formal algorithm.

Every node stores its record (`TreeNode`: the data of an `Entry` except the address, and the
number of requests at its location) and the list of its children in tour order. The node itself
is an element of this list, represented by the item `none`: the list consists of the children
with side `Left` in decreasing order of birth level, the node itself, and the children with side
`Right` in increasing order of birth level, with older children first among children of the same
side and birth level. Equivalently (`TourTree.WF`), the list is strictly increasing in the codes
of its items (`TourTree.itemCode`): a child is coded by the letter of the keys of `Algorithm`
(`branchToken` of its side, its birth level and its age) and the node itself by the end letter
`terminalToken`; `branchToken_lt_branchToken`, `branchToken_lt_terminal` and
`terminal_lt_branchToken` spell out this order.

The depth-first traversal that follows the children lists visits the nodes in the order
`TourTree.labeled`; the address of a node, which the implementation never stores, is the word of
the codes of the children on the path to it. The main result, `TourTree.WF.entries_pairwise`,
says that the traversal lists the entries in increasing order of their keys, that is, in the
tour order of the formal algorithm. Its proof is the argument of the paragraph on keys in the
description of the algorithm: the keys of all nodes visited through one item of a children list
begin with the address of the node followed by the code of the item, and the codes increase
along the list.
-/

@[expose] public section

namespace DeterministicInsertion

variable {α : Type*}

/-- **The order of a children list.** In the order of the codes, a child with side `Left` comes
before the node itself (`branchToken_lt_terminal`), which comes before a child with side `Right`
(`terminal_lt_branchToken`). Children with side `Left` are in decreasing and children with side
`Right` in increasing order of birth level, and among children of the same side and birth level
older children come first. -/
theorem branchToken_lt_branchToken {r r' : Bool} {j j' : ℤ} {a a' : ℕ} :
    branchToken r j a < branchToken r' j' a' ↔
      (r = false ∧ r' = true) ∨ r = r' ∧ ((if r then j < j' else j' < j) ∨ j = j' ∧ a < a') := by
  cases r <;> cases r' <;> simp [branchToken, orderToken_lt]

/-- A child with side `Left` comes before the node itself. -/
theorem branchToken_lt_terminal {r : Bool} {j : ℤ} {a : ℕ} :
    branchToken r j a < terminalToken ↔ r = false := by
  cases r <;> simp [branchToken, terminalToken, orderToken_lt]

/-- The node itself comes before a child with side `Right`. -/
theorem terminal_lt_branchToken {r : Bool} {j : ℤ} {a : ℕ} :
    terminalToken < branchToken r j a ↔ r = true := by
  cases r <;> simp [branchToken, terminalToken, orderToken_lt]

/-- The record of a node of the tree: the data of an `Entry` except its address, and the number
`copies` of requests received at its location. -/
structure TreeNode (α : Type*) where
  point : α
  age : ℕ
  birth : WithTop ℤ
  parent : Option (α × ℕ)
  right : Bool
  copies : ℕ

namespace TreeNode

/-- The entry of the formal algorithm described by a node with the given address. -/
def entry (n : TreeNode α) (address : List OrderToken) : Entry α :=
  ⟨n.point, n.age, n.birth, n.parent, n.right, address⟩

@[simp] theorem entry_point (n : TreeNode α) (a : List OrderToken) : (n.entry a).point = n.point :=
  rfl

@[simp] theorem entry_age (n : TreeNode α) (a : List OrderToken) : (n.entry a).age = n.age := rfl

@[simp] theorem entry_birth (n : TreeNode α) (a : List OrderToken) : (n.entry a).birth = n.birth :=
  rfl

@[simp] theorem entry_address (n : TreeNode α) (a : List OrderToken) :
    (n.entry a).address = a := rfl

/-- The code of a non-root node: the letter `branchToken` of its side, its birth level and its
age. -/
def code (n : TreeNode α) : OrderToken :=
  branchToken n.right (n.birth.untopD 0) n.age

/-- A code is never the end letter. -/
theorem code_ne_terminal (n : TreeNode α) : n.code ≠ terminalToken := by
  unfold code
  cases n.right <;> simp [branchToken, terminalToken, orderToken]

/-- Nodes of different ages have different codes. -/
theorem code_ne_of_age_ne {n m : TreeNode α} (h : n.age ≠ m.age) : n.code ≠ m.code := by
  intro he
  have := congrArg tokenAge he
  simp only [code, tokenAge_branch] at this
  exact h this

end TreeNode

/-- A tree with root `n` and the list `items` of the children of `n` in tour order, in which the
item `none` stands for `n` itself. -/
inductive TourTree (α : Type*) where
  | node (n : TreeNode α) (items : List (Option (TourTree α)))

namespace TourTree

/-- The record of the root. -/
def root : TourTree α → TreeNode α
  | node n _ => n

/-- The code of an item of a children list: the end letter `terminalToken` for the node itself,
and the code of the child otherwise. -/
def itemCode : Option (TourTree α) → OrderToken
  | none => terminalToken
  | some t => t.root.code

@[simp] theorem itemCode_none : itemCode (none : Option (TourTree α)) = terminalToken := rfl

@[simp] theorem itemCode_some (t : TourTree α) : itemCode (some t) = t.root.code := rfl

@[simp] theorem root_node (n : TreeNode α) (items : List (Option (TourTree α))) :
    (node n items).root = n := rfl

/-- Induction over trees: a property that passes from the children of a node to the node holds
for all trees. -/
@[elab_as_elim]
theorem induction {motive : TourTree α → Prop}
    (node : ∀ n items, (∀ t, some t ∈ items → motive t) → motive (TourTree.node n items))
    (t : TourTree α) : motive t :=
  @TourTree.rec α motive (fun items => ∀ t, some t ∈ items → motive t)
    (fun o => ∀ t, o = some t → motive t)
    (fun n items ih => node n items ih)
    (fun t h => absurd h List.not_mem_nil)
    (fun _ _ ih₁ ih₂ t ht => by
      rcases List.mem_cons.mp ht with h | h
      · exact ih₁ t h.symm
      · exact ih₂ t h)
    (fun t h => absurd h (by simp))
    (fun _ ih t h => by cases h; exact ih)
    t

mutual
/-- The nodes of a tree in the order of the depth-first traversal that follows the children
lists, each with its address, when the root has the address `addr`. A child `t` of a node with
address `addr` has the address `addr ++ [t.root.code]`. -/
def labeled (addr : List OrderToken) : TourTree α → List (TreeNode α × List OrderToken)
  | node n items => labeledItems addr n items

/-- The part of the traversal of the node `n`, with address `addr`, that follows the items
`items` of its children list. -/
def labeledItems (addr : List OrderToken) (n : TreeNode α) :
    List (Option (TourTree α)) → List (TreeNode α × List OrderToken)
  | [] => []
  | none :: rest => (n, addr) :: labeledItems addr n rest
  | some t :: rest => labeled (addr ++ [t.root.code]) t ++ labeledItems addr n rest
end

/-- The traversal of one item of the children list of the node `n` with address `addr`: the node
itself, or the subtree of a child. -/
def block (addr : List OrderToken) (n : TreeNode α) :
    Option (TourTree α) → List (TreeNode α × List OrderToken)
  | none => [(n, addr)]
  | some t => labeled (addr ++ [t.root.code]) t

/-- The traversal of the items of a children list, item by item. -/
theorem labeledItems_eq (addr : List OrderToken) (n : TreeNode α)
    (items : List (Option (TourTree α))) :
    labeledItems addr n items = items.flatMap (block addr n) := by
  induction items with
  | nil => rfl
  | cons i rest ih =>
    cases i <;> simp [labeledItems, block, ih]

/-- The traversal of a node: the traversals of the items of its children list, in order. -/
theorem labeled_node (addr : List OrderToken) (n : TreeNode α)
    (items : List (Option (TourTree α))) :
    labeled addr (node n items) = items.flatMap (block addr n) := by
  rw [labeled, labeledItems_eq]

/-- The entries of the formal algorithm described by the nodes of a tree, in traversal order. -/
def entries (addr : List OrderToken) (t : TourTree α) : List (Entry α) :=
  (t.labeled addr).map fun q => q.1.entry q.2

/-- The address of every node of a tree extends the address of its root. -/
theorem labeled_prefix (t : TourTree α) {addr : List OrderToken}
    {q : TreeNode α × List OrderToken} (hq : q ∈ t.labeled addr) : ∃ w, q.2 = addr ++ w := by
  induction t using TourTree.induction generalizing addr q with
  | node n items ih =>
    rw [labeled_node, List.mem_flatMap] at hq
    obtain ⟨i, hi, hq⟩ := hq
    cases i with
    | none =>
      obtain rfl := List.mem_singleton.mp hq
      exact ⟨[], by simp⟩
    | some t =>
      obtain ⟨w, hw⟩ := ih t hi hq
      exact ⟨[t.root.code] ++ w, by simp [hw]⟩

/-- The key of a node visited through the item `i` of the children list of a node with address
`addr` begins with `addr` followed by the code of `i`. -/
theorem block_key {addr : List OrderToken} {n : TreeNode α} {i : Option (TourTree α)}
    {q : TreeNode α × List OrderToken} (hq : q ∈ block addr n i) :
    ∃ w, q.2 ++ [terminalToken] = addr ++ itemCode i :: w := by
  cases i with
  | none =>
    obtain rfl := List.mem_singleton.mp hq
    exact ⟨[], rfl⟩
  | some t =>
    obtain ⟨w, hw⟩ := labeled_prefix t hq
    exact ⟨w ++ [terminalToken], by simp [hw]⟩

/-- The invariant of the children lists: every children list is strictly increasing in the codes
of its items and contains the node itself. -/
inductive WF : TourTree α → Prop
  | node {n : TreeNode α} {items : List (Option (TourTree α))} :
      items.Pairwise (fun i j => itemCode i < itemCode j) → none ∈ items →
      (∀ t, some t ∈ items → WF t) → WF (TourTree.node n items)

/-- The traversal visits the root of a tree whose children lists contain the node itself. -/
theorem WF.root_mem {t : TourTree α} (ht : t.WF) (addr : List OrderToken) :
    (t.root, addr) ∈ t.labeled addr := by
  obtain ⟨-, hn, -⟩ := ht
  rw [labeled_node, List.mem_flatMap]
  exact ⟨none, hn, List.mem_singleton_self _⟩

/-- A leaf: a node whose children list contains only the node itself. -/
theorem wf_leaf (n : TreeNode α) : (node n [none]).WF :=
  WF.node (List.pairwise_singleton _ _) (List.mem_singleton_self _) (fun t ht => by simp at ht)

@[simp] theorem labeled_leaf (n : TreeNode α) (addr : List OrderToken) :
    (node n [none]).labeled addr = [(n, addr)] := by
  simp [labeled_node, block]

/-- **The traversal lists the nodes in the tour order.** If every children list is increasing in
the codes of its items, then the keys `address ++ [terminalToken]` of the nodes increase along the
traversal. -/
theorem WF.labeled_pairwise {t : TourTree α} (ht : t.WF) (addr : List OrderToken) :
    (t.labeled addr).Pairwise fun p q => p.2 ++ [terminalToken] < q.2 ++ [terminalToken] := by
  induction ht generalizing addr with
  | @node n items hsorted _ _ ih =>
    rw [labeled_node, List.pairwise_flatMap]
    refine ⟨fun i _ => ?_, hsorted.imp fun {i j} hij p hp q hq => ?_⟩
    · cases i with
      | none => exact List.pairwise_singleton _ _
      | some t => exact ih t ‹_› _
    · obtain ⟨u, hu⟩ := block_key hp
      obtain ⟨v, hv⟩ := block_key hq
      rw [hu, hv]
      exact List.Lex.append_left _ (List.Lex.rel hij) addr

/-- The entries of a tree with increasing children lists, in traversal order, are in the tour
order of the formal algorithm (`Entry.before`). -/
theorem WF.entries_pairwise {t : TourTree α} (ht : t.WF) (addr : List OrderToken) :
    (t.entries addr).Pairwise Entry.before :=
  List.pairwise_map.mpr (ht.labeled_pairwise addr)

/-- In particular, the traversal visits every node once. -/
theorem WF.labeled_nodup {t : TourTree α} (ht : t.WF) (addr : List OrderToken) :
    (t.labeled addr).Nodup :=
  (ht.labeled_pairwise addr).imp fun {p q} h (he : p = q) => lt_irrefl _ (he ▸ h)

mutual
/-- The size of a tree: its number of nodes plus the total length of its children lists. Every
pass over the tree in `UnitCost` costs a bounded number of operations per unit of size. -/
def size : TourTree α → ℕ
  | node _ items => 1 + sizeItems items

/-- The total size of the items of a children list: one per item, plus the sizes of the
children. -/
def sizeItems : List (Option (TourTree α)) → ℕ
  | [] => 0
  | none :: rest => 1 + sizeItems rest
  | some t :: rest => 1 + size t + sizeItems rest
end

/-- A tree with `k` nodes, each listed once in its own children list, has size at most
`3k - 1`: the nodes, the items standing for the nodes themselves, and the items of the children,
at most one per node except the root. -/
theorem WF.size_le {t : TourTree α} (ht : t.WF) (addr : List OrderToken) :
    t.size + 1 ≤ 3 * (t.labeled addr).length := by
  classical
  induction ht generalizing addr with
  | @node n items _ hself _ ih =>
    have key : ∀ l : List (Option (TourTree α)), l ⊆ items →
        sizeItems l + 2 * (if none ∈ l then 1 else 0) ≤ 3 * (l.flatMap (block addr n)).length := by
      intro l hl
      induction l with
      | nil => simp [sizeItems]
      | cons i rest ihl =>
        have hrest := ihl (fun j hj => hl (List.mem_cons_of_mem _ hj))
        cases i with
        | none =>
          simp only [sizeItems, List.flatMap_cons, block, List.length_append, List.length_singleton,
            List.mem_cons, true_or, ite_true]
          by_cases hn : none ∈ rest <;> simp only [hn, ite_true, ite_false] at hrest <;> omega
        | some t =>
          have ht := ih t (hl List.mem_cons_self) (addr ++ [t.root.code])
          simp only [sizeItems, List.flatMap_cons, block, List.length_append, List.mem_cons,
            reduceCtorEq, false_or]
          by_cases hn : none ∈ rest <;> simp only [hn, ite_true, ite_false] at hrest ⊢ <;> omega
    have h := key items (List.Subset.refl _)
    rw [ite_eq_left hself] at h
    rw [labeled_node, size]
    omega

end TourTree

end DeterministicInsertion
