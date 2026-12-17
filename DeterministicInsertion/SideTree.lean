module

public import DeterministicInsertion.LevelTree

/-!
# Level trees with any candidate parents and any sides at the root

A `LevelTree` records the tree built by the algorithm of Section `sec:alg-desc`, including its
two decisions: the field `priority` says that the parent of a node is the *oldest* candidate of
Step 1, and the field `sign` is the side rule of Step 2, with all children of the root on the
right. A `SideTree` has the same data and the same properties, except that

* the parent of a node may be *any* candidate of Step 1: there is no field `priority`, only the
  bounds `r_b < d(π(p), p) ≤ r_{b+1}` of Lemma `lem:invariants`(b) and separation of the nets
  (Lemma `lem:invariants`(a));
* the sides of the children of the root are *arbitrary*: the side rule `sign` is only required
  for nodes whose parent is not the root.

This is the setting of two remarks of the paper. Remark `rem:line` modifies Step 2 for the
children of the root (see `Line/Modified.lean`), and the remark after Corollary
`cor:parent-monotone` observes that separation can replace the priority rule
(`SeparatedParents.lean`). Every `LevelTree` is a `SideTree` (`LevelTree.toSideTree`).

The tour order is again the lexicographic order of the keys. The lemmas below about the maps
`up j` (written `up_j` in the paper, Section `sec:alg-desc`, paragraph "Ancestors") and the
refinement lemma `up_lt_lifts` (Lemma `lem:refinement`(a)) are those of `LevelTree`, with the
same proofs; they do not use the priority rule or the side rule.
-/

@[expose] public section

namespace DeterministicInsertion

open scoped Classical

/-- The tree of a run of a variant of the algorithm in which the parent is any candidate of
Step 1 and the children of the root may lie on either side. The fields are those of
`LevelTree` without `priority`, and with the side rule `sign` only for nodes whose parent is not
the root. The nodes are the elements of `V`; a node `p` carries its request `point p`, its birth
level `b(p) = birth p` (for the root `ρ`, `b(ρ) = +∞`: the value of `birth root` is never
used), its parent `π(p) = parent p`, its arrival index `α(p) = age p`, its side
(`σ(p) = Right` iff `right p = true`), and its address `addr(p) = address p`
(Section `sec:alg-desc`, paragraph "Keys"). -/
structure SideTree (V β : Type*) [PseudoMetricSpace β] where
  root : V
  point : V → β
  birth : V → ℤ
  parent : V → V
  age : V → ℕ
  right : V → Bool
  address : V → List OrderToken
  /-- Distinct nodes have distinct addresses, hence distinct keys. -/
  address_inj : Function.Injective address
  /-- Lemma `lem:invariants`(b) and the definition of addresses: for `p ≠ ρ` with parent
  `a = π(p)` and birth level `h = b(p)`, the parent is older, `a ∈ N_{h+1}`,
  `r_h < d(a, p) ≤ r_{h+1}`, and `addr(p) = addr(a) λ(p)` with the letter
  `λ(p) = (σ(p), h, α(p))`. -/
  edge : ∀ p, p ≠ root →
    let a := parent p
    let h := birth p
    age a < age p ∧ (a = root ∨ h + 1 ≤ birth a) ∧
      scale h < dist (point a) (point p) ∧ dist (point a) (point p) ≤ scale (h + 1) ∧
      address p = address a ++ branchKey (right p) h (age p)
  /-- The side rule of Step 2 for a node `p` whose parent `c = π(p)` is not the root: with
  `a = π(c)`, `σ(p) = σ(c)` if `d(a, c) ≤ d(a, p)`, and the opposite side otherwise. -/
  sign : ∀ p, p ≠ root → parent p ≠ root →
    right p = if dist (point (parent (parent p))) (point (parent p)) ≤
        dist (point (parent (parent p))) (point p)
      then right (parent p) else !(right (parent p))
  /-- Lemma `lem:invariants`(a): the net `N_j = {p : p = ρ ∨ j ≤ b(p)}` is `r_j`-separated. -/
  separated : ∀ j p q, p ≠ q → (p = root ∨ j ≤ birth p) → (q = root ∨ j ≤ birth q) →
    scale j < dist (point p) (point q)
  /-- The letters of the address of a node of `N_j` have birth levels at least `j`. -/
  tokens : ∀ j p, (p = root ∨ j ≤ birth p) → ∀ t ∈ address p,
    ∃ b k i, j ≤ k ∧ t = branchToken b k i

/-- Forget the priority rule and the sides of the children of the root. -/
def LevelTree.toSideTree {V β : Type*} [PseudoMetricSpace β] (T : LevelTree V β) :
    SideTree V β where
  root := T.root
  point := T.point
  birth := T.birth
  parent := T.parent
  age := T.age
  right := T.right
  address := T.address
  address_inj := T.address_inj
  edge := T.edge
  sign p hp ha := by rw [T.sign p hp, ite_eq_right ha]
  separated := T.separated
  tokens := T.tokens

/-- In the algorithm, every child of the root is placed on the right (Step 2). -/
theorem LevelTree.right_of_parent_root {V β : Type*} [PseudoMetricSpace β] (T : LevelTree V β)
    {p : V} (hp : p ≠ T.root) (ha : T.parent p = T.root) : T.right p = true := by
  rw [T.sign p hp, ite_eq_left ha]

namespace SideTree

variable {V β : Type*} [PseudoMetricSpace β] (T : SideTree V β)

/-- `p` is present at level `j`, that is, `p ∈ N_j`. -/
def At (j : ℤ) (p : V) : Prop := p = T.root ∨ j ≤ T.birth p

theorem at_root (j : ℤ) : T.At j T.root := Or.inl rfl

theorem At.of_le {T : SideTree V β} {j k : ℤ} {p : V} (h : T.At k p) (hjk : j ≤ k) : T.At j p :=
  h.imp_right hjk.trans

/-- The key of a node; the tour order is the lexicographic order of the keys. -/
def key (p : V) : List OrderToken := T.address p ++ [terminalToken]

theorem key_inj : Function.Injective T.key := fun _ _ he =>
  T.address_inj (List.append_cancel_right he)

theorem point_inj : Function.Injective T.point := by
  intro p q he
  by_contra hn
  have hl := T.separated (min (T.birth p) (T.birth q)) p q hn
    (Or.inr (min_le_left _ _)) (Or.inr (min_le_right _ _))
  rw [he, dist_self] at hl
  exact (not_lt_of_ge (scale_pos _).le) hl

theorem parent_ne {p : V} (hp : p ≠ T.root) : T.parent p ≠ p := by
  intro he
  have h := (T.edge p hp).1
  rw [he] at h
  exact lt_irrefl _ h

/-- `up_j(p)`: the node `p` itself if it is present at level `j + 1`, and its parent otherwise. -/
noncomputable def up (j : ℤ) (p : V) : V := by
  classical
  exact if T.At (j + 1) p then p else T.parent p

theorem up_self {j : ℤ} {p : V} (h : T.At (j + 1) p) : T.up j p = p := by
  classical
  exact ite_eq_left h

theorem up_parent {j : ℤ} {p : V} (h : ¬ T.At (j + 1) p) : T.up j p = T.parent p := by
  classical
  exact ite_eq_right h

theorem newborn {j : ℤ} {p : V} (h : T.At j p) (hn : ¬ T.At (j + 1) p) :
    p ≠ T.root ∧ T.birth p = j := by
  have hr : p ≠ T.root := fun he => hn (Or.inl he)
  have hl := h.resolve_left hr
  have hh : ¬ j + 1 ≤ T.birth p := fun he => hn (Or.inr he)
  exact ⟨hr, by omega⟩

theorem up_at {j : ℤ} {p : V} (h : T.At j p) : T.At (j + 1) (T.up j p) := by
  by_cases hn : T.At (j + 1) p
  · rwa [T.up_self hn]
  · obtain ⟨hr, hj⟩ := T.newborn h hn
    rw [T.up_parent hn, ← hj]
    exact (T.edge p hr).2.1

theorem up_dist {j : ℤ} {p : V} (h : T.At j p) :
    dist (T.point (T.up j p)) (T.point p) ≤ scale (j + 1) := by
  by_cases hn : T.At (j + 1) p
  · rw [T.up_self hn, dist_self]
    exact (scale_pos _).le
  · obtain ⟨hr, hj⟩ := T.newborn h hn
    rw [T.up_parent hn, ← hj]
    exact (T.edge p hr).2.2.2.1

/-- A node of `N_j` that is not its own `up_j` is a child of it with birth level `j`. -/
theorem child_of_up_ne {j : ℤ} {p : V} (hp : T.At j p) (hne : T.up j p ≠ p) :
    p ≠ T.root ∧ T.birth p = j ∧ T.parent p = T.up j p := by
  have hn : ¬ T.At (j + 1) p := fun h => hne (T.up_self h)
  exact ⟨(T.newborn hp hn).1, (T.newborn hp hn).2, (T.up_parent hn).symm⟩

theorem up_extension {j : ℤ} {p : V} (hp : T.At j p) :
    ∃ d u, NearToken j d ∧ T.key p = T.address (T.up j p) ++ d :: u := by
  by_cases hn : T.At (j + 1) p
  · exact ⟨terminalToken, [], Or.inl rfl, by rw [T.up_self hn]; rfl⟩
  · obtain ⟨hr, hk⟩ := T.newborn hp hn
    refine ⟨branchToken (T.right p) j (T.age p), [terminalToken], Or.inr ⟨_, _, rfl⟩, ?_⟩
    rw [T.up_parent hn]
    unfold key
    rw [(T.edge p hr).2.2.2.2, hk, List.append_assoc]
    rfl

/-- Lemma `lem:refinement`(a) for one level: if `up_j(p) ≺ up_j(q)` then `p ≺ q`. -/
theorem up_lt_lifts {j : ℤ} {p q : V} (hp : T.At j p) (hq : T.At j q)
    (h : T.key (T.up j p) < T.key (T.up j q)) : T.key p < T.key q := by
  obtain ⟨d, u, hd, he⟩ := T.up_extension hp
  obtain ⟨c, v, hc, hf⟩ := T.up_extension hq
  have htokens {x : V} (hx : T.At (j + 1) x) (t : OrderToken) (ht : t ∈ T.address x) :
      OldToken j t := by
    obtain ⟨b, k, i, hk, he⟩ := T.tokens (j + 1) x hx t ht
    exact ⟨b, k, i, by omega, he⟩
  rw [he, hf]
  exact compare_through_level (htokens (T.up_at hp)) (htokens (T.up_at hq)) h hd hc u v

/-- The key of a child `x` of `c` with birth level `k` and side `Right` comes after the key of
`c`, and with side `Left` before it: the definition of the block of `c` at level `k`. -/
theorem key_child_lt_iff {x : V} (hx : x ≠ T.root) :
    (T.key (T.parent x) < T.key x ↔ T.right x = true) ∧
      (T.key x < T.key (T.parent x) ↔ T.right x = false) := by
  have ha : T.key x = T.address (T.parent x) ++ branchKey (T.right x) (T.birth x) (T.age x) ++
      [terminalToken] := by
    unfold key
    rw [(T.edge x hx).2.2.2.2]
  cases hr : T.right x
  · have h := left_branch_before_parent (T.address (T.parent x)) [terminalToken] (T.birth x)
      (T.age x)
    rw [hr] at ha
    rw [← ha] at h
    exact ⟨⟨fun h' => absurd (h.trans h') (lt_irrefl _), by simp⟩, ⟨fun _ => rfl, fun _ => h⟩⟩
  · have h := parent_before_right_branch (T.address (T.parent x)) [terminalToken] (T.birth x)
      (T.age x)
    rw [hr] at ha
    rw [← ha] at h
    exact ⟨⟨fun _ => rfl, fun _ => h⟩, ⟨fun h' => absurd (h.trans h') (lt_irrefl _), by simp⟩⟩

/-- A child `x` of a non-root node `c` is closer to `c` than the parent `a` of `c` is:
`d(c, x) ≤ r_{b(x)+1} ≤ r_{b(c)} < d(a, c)`, by Lemma `lem:invariants`(b) for `x` and for `c`,
since `b(x) + 1 ≤ b(c)`. -/
theorem child_dist_lt {x : V} (hx : x ≠ T.root) (hc : T.parent x ≠ T.root) :
    dist (T.point (T.parent x)) (T.point x) <
      dist (T.point (T.parent (T.parent x))) (T.point (T.parent x)) := by
  obtain ⟨-, hb, -, hxd, -⟩ := T.edge x hx
  obtain ⟨-, -, hcd, -, -⟩ := T.edge (T.parent x) hc
  calc dist (T.point (T.parent x)) (T.point x) ≤ scale (T.birth x + 1) := hxd
    _ ≤ scale (T.birth (T.parent x)) := scale_strictMono.monotone (hb.resolve_left hc)
    _ < _ := hcd

/-- Strong induction along the tree: a property that holds for the root, and for every other
node whenever it holds for its parent, holds for all nodes (parents are older). -/
theorem parent_induction {P : V → Prop} (hroot : P T.root)
    (hstep : ∀ p, p ≠ T.root → P (T.parent p) → P p) (p : V) : P p := by
  induction hn : T.age p using Nat.strong_induction_on generalizing p with
  | _ n ih =>
    by_cases hp : p = T.root
    · exact hp ▸ hroot
    · exact hstep p hp (ih _ (hn ▸ (T.edge p hp).1) _ rfl)

end SideTree

theorem LevelTree.toSideTree_at {V β : Type*} [PseudoMetricSpace β] (T : LevelTree V β)
    (j : ℤ) (p : V) : T.toSideTree.At j p ↔ T.At j p := Iff.rfl

theorem LevelTree.toSideTree_key {V β : Type*} [PseudoMetricSpace β] (T : LevelTree V β)
    (p : V) : T.toSideTree.key p = T.key p := rfl

theorem LevelTree.toSideTree_up {V β : Type*} [PseudoMetricSpace β] (T : LevelTree V β)
    (j : ℤ) (p : V) : T.toSideTree.up j p = T.up j p := by
  by_cases h : T.At (j + 1) p
  · rw [T.up_self h, T.toSideTree.up_self h]
  · rw [T.up_parent h, T.toSideTree.up_parent h]
    rfl

end DeterministicInsertion
