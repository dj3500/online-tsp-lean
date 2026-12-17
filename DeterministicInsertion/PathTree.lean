module

public import DeterministicInsertion.SteinerTree
public import DeterministicInsertion.Extensions.Pieces

/-!
# Paths as spanning trees

A path `y_1, …, y_k` is the tree with the edges `s(y_i, y_{i+1})` between consecutive points.
This file proves the facts about such trees that the online Steiner tree corollary
(`cor:steiner`) needs.

* `pathEdges l`: the edges `s(p, q)` between consecutive points `p ≠ q` of the list `l`.
  Consecutive copies of a repeated point give no edge (they would be loops), and
  `pathEdges_expand` shows that writing every point of a path several times in a row, as the
  tour of the algorithm does for repeated requests (`expand`), does not change its edges.
* `edgeCost_pathEdges_le`: the cost of these edges is at most the length `linearLength l` of
  the path.
* `isTreeOn_pathEdges`: if `l` has no repeated points, then its edges form a spanning tree of
  its points, a path. A connected graph on `k` vertices with `k - 1` edges is a tree
  (`isTreeOn_iff`).
* `isTreeOn_insert_pendant`: adding a new point `x` with one edge `s(u, x)` to a point `u` of
  the path also gives a spanning tree, of the points of the path and `x`.
* `oneSwapStep_insert`: inserting a new point `x` into a path after a nonempty prefix changes
  its edges by one edge `s(u, x)` at the new point, which gives a spanning tree, followed by at
  most one *swap* whose added edge is also incident to `x`: the edge `s(u, v)` of the path is
  exchanged for `s(x, v)`. If `x` is inserted at the end of the path, no swap is needed.
  `OneSwapStep` (in `SteinerTree`) states this formally.
* `nonempty_steinerTree` and `exists_tour_le_two_mul_steinerOpt`: every nonempty list of
  terminals has a Steiner tree (the path through them), so `OPT ≤ 2 * OPT_ST`.
-/

@[expose] public section

open Finset

namespace DeterministicInsertion

variable {β : Type*} [DecidableEq β]

/-- The edges of the walk that starts at `a` and then visits the points of `l` in order: the
pairs `s(p, q)` of consecutive points with `p ≠ q`. -/
def edgesFrom (a : β) : List β → Finset (Sym2 β)
  | [] => ∅
  | b :: l => if a = b then edgesFrom b l else insert s(a, b) (edgesFrom b l)

/-- The edges of the path that visits the points of `l` in order: the pairs `s(p, q)` of
consecutive points of `l` with `p ≠ q`. A point repeated in a row gives no edge. -/
def pathEdges : List β → Finset (Sym2 β)
  | [] => ∅
  | a :: l => edgesFrom a l

@[simp] theorem edgesFrom_nil (a : β) : edgesFrom a [] = ∅ := rfl

/-- A repeated point gives no edge. -/
theorem edgesFrom_cons_self (a : β) (l : List β) : edgesFrom a (a :: l) = edgesFrom a l := by
  simp [edgesFrom]

/-- A step to a different point gives the edge `s(a, b)`. -/
theorem edgesFrom_cons_of_ne {a b : β} (h : a ≠ b) (l : List β) :
    edgesFrom a (b :: l) = insert s(a, b) (edgesFrom b l) := by
  simp [edgesFrom, h]

theorem edgesFrom_subset_cons (a b : β) (l : List β) : edgesFrom b l ⊆ edgesFrom a (b :: l) := by
  by_cases h : a = b
  · subst h
    rw [edgesFrom_cons_self]
  · rw [edgesFrom_cons_of_ne h]
    exact Finset.subset_insert _ _

/-- The endpoints of the edges of a walk are points of the walk. -/
theorem mem_of_mem_edgesFrom {a : β} {l : List β} {e : Sym2 β} (he : e ∈ edgesFrom a l)
    {y : β} (hy : y ∈ e) : y ∈ a :: l := by
  induction l generalizing a with
  | nil => simp at he
  | cons b l ih =>
    by_cases hab : a = b
    · subst hab
      rw [edgesFrom_cons_self] at he
      exact List.mem_cons_of_mem _ (ih he)
    · rw [edgesFrom_cons_of_ne hab] at he
      rcases Finset.mem_insert.mp he with rfl | he
      · rcases Sym2.mem_iff.mp hy with rfl | rfl <;> simp
      · exact List.mem_cons_of_mem _ (ih he)

/-- The edges of a walk are not loops. -/
theorem not_isDiag_of_mem_edgesFrom {a : β} {l : List β} {e : Sym2 β}
    (he : e ∈ edgesFrom a l) : ¬ e.IsDiag := by
  induction l generalizing a with
  | nil => simp at he
  | cons b l ih =>
    by_cases hab : a = b
    · subst hab
      rw [edgesFrom_cons_self] at he
      exact ih he
    · rw [edgesFrom_cons_of_ne hab] at he
      rcases Finset.mem_insert.mp he with rfl | he
      · simpa using hab
      · exact ih he

/-- The endpoints of the edges of a path are points of the path. -/
theorem mem_of_mem_pathEdges {l : List β} {e : Sym2 β} (he : e ∈ pathEdges l) {y : β}
    (hy : y ∈ e) : y ∈ l := by
  cases l with
  | nil => simp [pathEdges] at he
  | cons a l => exact mem_of_mem_edgesFrom he hy

/-- Every edge of `pathEdges l` joins two distinct points of `l`. -/
theorem pathEdges_edge_mem (l : List β) :
    ∀ e ∈ pathEdges l, ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ l.toFinset := by
  intro e he
  cases l with
  | nil => simp [pathEdges] at he
  | cons a l =>
    exact ⟨not_isDiag_of_mem_edgesFrom he,
      fun v hv => List.mem_toFinset.mpr (mem_of_mem_edgesFrom he hv)⟩

/-- The edges of a concatenation: those of the first part, and those of the walk that continues
from the last point of the first part. -/
theorem edgesFrom_append (a : β) (l r : List β) :
    edgesFrom a (l ++ r) = edgesFrom a l ∪ edgesFrom (l.getLastD a) r := by
  induction l generalizing a with
  | nil => simp
  | cons b l ih =>
    simp only [List.cons_append, List.getLastD_cons]
    by_cases hab : a = b
    · subst hab
      rw [edgesFrom_cons_self, edgesFrom_cons_self, ih]
    · rw [edgesFrom_cons_of_ne hab, edgesFrom_cons_of_ne hab, ih, Finset.insert_union]

/-- The edges of the path `l ++ u :: r`: those of `l ++ [u]`, and those of the walk from `u`
through `r`. -/
theorem pathEdges_append_cons (l : List β) (u : β) (r : List β) :
    pathEdges (l ++ u :: r) = pathEdges (l ++ [u]) ∪ edgesFrom u r := by
  cases l with
  | nil => simp [pathEdges]
  | cons a l =>
    simp only [List.cons_append, pathEdges]
    rw [show l ++ u :: r = (l ++ [u]) ++ r by simp, edgesFrom_append, List.getLastD_concat]

/-- A walk without repeated points has one edge for each step. -/
theorem card_edgesFrom {a : β} {l : List β} (hnd : (a :: l).Nodup) :
    (edgesFrom a l).card = l.length := by
  induction l generalizing a with
  | nil => rfl
  | cons b l ih =>
    obtain ⟨ha, hnd'⟩ := List.nodup_cons.mp hnd
    have hab : a ≠ b := fun h => ha (h ▸ List.mem_cons_self)
    have hnot : s(a, b) ∉ edgesFrom b l :=
      fun h => ha (mem_of_mem_edgesFrom h (Sym2.mem_mk_left a b))
    rw [edgesFrom_cons_of_ne hab, Finset.card_insert_of_notMem hnot, ih hnd', List.length_cons]

/-- Copies of the starting point give no edges. -/
theorem edgesFrom_replicate_append (a : β) (n : ℕ) (l : List β) :
    edgesFrom a (List.replicate n a ++ l) = edgesFrom a l := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, List.cons_append, edgesFrom_cons_self, ih]

/-- Writing every point of a walk at least once and several times in a row (`expand`) does not
change its edges. -/
theorem edgesFrom_expand (ys : List β) (a : β) {w : List β} (hw : ∀ p ∈ w, p ∈ ys) :
    edgesFrom a (expand ys w) = edgesFrom a w := by
  induction w generalizing a with
  | nil => rfl
  | cons p w ih =>
    have hp := List.count_pos_iff.mpr (hw p List.mem_cons_self)
    obtain ⟨n, hn⟩ : ∃ n, ys.count p = n + 1 := ⟨ys.count p - 1, by omega⟩
    have hrest := ih p fun q hq => hw q (List.mem_cons_of_mem _ hq)
    rw [expand_cons, hn, List.replicate_succ, List.cons_append]
    by_cases hap : a = p
    · subst hap
      rw [edgesFrom_cons_self, edgesFrom_cons_self, edgesFrom_replicate_append, hrest]
    · rw [edgesFrom_cons_of_ne hap, edgesFrom_cons_of_ne hap, edgesFrom_replicate_append, hrest]

/-- Writing every point of a path several times in a row (`expand`, for repeated requests) does
not change the edges of the path: the copies of a point are not joined by edges. -/
theorem pathEdges_expand (ys : List β) {w : List β} (hw : ∀ p ∈ w, p ∈ ys) :
    pathEdges (expand ys w) = pathEdges w := by
  cases w with
  | nil => rfl
  | cons p w =>
    have hp := List.count_pos_iff.mpr (hw p List.mem_cons_self)
    obtain ⟨n, hn⟩ : ∃ n, ys.count p = n + 1 := ⟨ys.count p - 1, by omega⟩
    rw [expand_cons, hn, List.replicate_succ, List.cons_append]
    change edgesFrom p (List.replicate n p ++ expand ys w) = edgesFrom p w
    rw [edgesFrom_replicate_append,
      edgesFrom_expand ys p fun q hq => hw q (List.mem_cons_of_mem _ hq)]

section Cost

variable [PseudoMetricSpace β]

/-- Adding an edge increases the cost by at most its length. -/
theorem edgeCost_insert_le (e : Sym2 β) (E : Finset (Sym2 β)) :
    edgeCost (insert e E) ≤ edgeLength e + edgeCost E := by
  by_cases he : e ∈ E
  · rw [Finset.insert_eq_of_mem he]
    linarith [edgeLength_nonneg e]
  · rw [edgeCost, Finset.sum_insert he]
    rfl

/-- The cost of the edges of a walk is at most its length: every edge is a step of the walk. -/
theorem edgeCost_edgesFrom_le (a : β) (l : List β) : edgeCost (edgesFrom a l) ≤ pathFrom a l := by
  induction l generalizing a with
  | nil => simp [edgeCost, pathFrom]
  | cons b l ih =>
    by_cases hab : a = b
    · subst hab
      rw [edgesFrom_cons_self, pathFrom, dist_self, zero_add]
      exact ih a
    · rw [edgesFrom_cons_of_ne hab, pathFrom]
      exact (edgeCost_insert_le _ _).trans (by rw [edgeLength_mk]; linarith [ih b])

/-- The cost of the edges of a path is at most its length (with equality if no edge is
repeated, which we do not need). -/
theorem edgeCost_pathEdges_le (l : List β) : edgeCost (pathEdges l) ≤ Extension.linearLength l := by
  cases l with
  | nil => simp [pathEdges, edgeCost, Extension.linearLength]
  | cons a l => exact edgeCost_edgesFrom_le a l

end Cost

/-- Along a walk whose edges are in `E`, every point of the walk can be reached from its first
point in the graph `edgeGraph V E`. -/
theorem edgeGraph_reachable {V : Finset β} {E : Finset (Sym2 β)} {a : β} {l : List β}
    (hV : ∀ y ∈ a :: l, y ∈ V) (hE : edgesFrom a l ⊆ E) {y : β} (hy : y ∈ a :: l)
    (ha : a ∈ V) (hyV : y ∈ V) :
    (edgeGraph V E).Reachable ⟨a, ha⟩ ⟨y, hyV⟩ := by
  induction l generalizing a with
  | nil =>
    obtain rfl := List.mem_singleton.mp hy
    rfl
  | cons b l ih =>
    have hbV : b ∈ V := hV b (List.mem_cons_of_mem _ List.mem_cons_self)
    have hab : (edgeGraph V E).Reachable ⟨a, ha⟩ ⟨b, hbV⟩ := by
      by_cases h : a = b
      · subst h
        rfl
      · refine SimpleGraph.Adj.reachable ⟨fun he => h (congrArg Subtype.val he), hE ?_⟩
        rw [edgesFrom_cons_of_ne h]
        exact Finset.mem_insert_self _ _
    rcases List.mem_cons.mp hy with rfl | hy
    · rfl
    · exact hab.trans (ih (fun z hz => hV z (List.mem_cons_of_mem _ hz))
        ((edgesFrom_subset_cons a b l).trans hE) hy hbV)

omit [DecidableEq β] in
/-- If every point of `V` can be reached from one point, the graph is connected. -/
theorem edgeGraph_connected {V : Finset β} {E : Finset (Sym2 β)} {a : β} (ha : a ∈ V)
    (h : ∀ v : V, (edgeGraph V E).Reachable ⟨a, ha⟩ v) : (edgeGraph V E).Connected :=
  (SimpleGraph.connected_iff _).mpr ⟨fun u v => (h u).symm.trans (h v), ⟨⟨a, ha⟩⟩⟩

/-- **A path is a spanning tree.** If `w` is a nonempty list without repeated points, then the
edges between its consecutive points form a tree with vertex set the points of `w`: the graph is
connected along `w` (`edgeGraph_reachable`), and it has `|w| - 1` edges (`card_edgesFrom`). -/
theorem isTreeOn_pathEdges {w : List β} (hnd : w.Nodup) (hne : w ≠ []) :
    IsTreeOn w.toFinset (pathEdges w) := by
  obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil hne
  rw [isTreeOn_iff (pathEdges_edge_mem _)]
  have ha : a ∈ (a :: l).toFinset := List.mem_toFinset.mpr List.mem_cons_self
  refine ⟨edgeGraph_connected ha fun ⟨v, hv⟩ => edgeGraph_reachable
    (fun y hy => List.mem_toFinset.mpr hy) subset_rfl (List.mem_toFinset.mp hv) ha hv, ?_⟩
  rw [List.toFinset_card_of_nodup hnd, List.length_cons]
  exact congrArg (· + 1) (card_edgesFrom hnd)

/-- **A path with a pendant edge is a spanning tree.** If `w` has no repeated points, `u ∈ w`
and `x ∉ w`, then the edges of `w` together with `s(u, x)` form a tree with vertex set the
points of `w` and `x`: it is connected, since `x` is joined to `u`, and it has one edge more and
one vertex more than the path `w`. -/
theorem isTreeOn_insert_pendant {w : List β} {u x : β} (hnd : w.Nodup) (hu : u ∈ w)
    (hx : x ∉ w) : IsTreeOn (insert x w.toFinset) (insert s(u, x) (pathEdges w)) := by
  obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem hu)
  have hux : u ≠ x := fun h => hx (h ▸ hu)
  have hmem : ∀ y ∈ a :: l, y ∈ insert x (a :: l).toFinset :=
    fun y hy => Finset.mem_insert_of_mem (List.mem_toFinset.mpr hy)
  have hE : ∀ e ∈ insert s(u, x) (pathEdges (a :: l)),
      ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ insert x (a :: l).toFinset := by
    intro e he
    rcases Finset.mem_insert.mp he with rfl | he
    · refine ⟨by simpa using hux, fun v hv => ?_⟩
      rcases Sym2.mem_iff.mp hv with rfl | rfl
      · exact hmem _ hu
      · exact Finset.mem_insert_self _ _
    · exact ⟨not_isDiag_of_mem_edgesFrom he, fun v hv => hmem v (mem_of_mem_edgesFrom he hv)⟩
  rw [isTreeOn_iff hE]
  have ha := hmem a List.mem_cons_self
  have hw (y : β) (hy : y ∈ a :: l) (hyV : y ∈ insert x (a :: l).toFinset) :=
    edgeGraph_reachable (E := insert s(u, x) (pathEdges (a :: l))) hmem
      (Finset.subset_insert _ _) hy ha hyV
  refine ⟨edgeGraph_connected ha fun ⟨v, hv⟩ => ?_, ?_⟩
  · rcases Finset.mem_insert.mp hv with rfl | hv'
    · exact (hw u hu (hmem u hu)).trans (SimpleGraph.Adj.reachable
        ⟨fun h => hux (congrArg Subtype.val h), Finset.mem_insert_self _ _⟩)
    · exact hw v (List.mem_toFinset.mp hv') hv
  · have hnot : s(u, x) ∉ pathEdges (a :: l) :=
      fun h => hx (mem_of_mem_pathEdges h (Sym2.mem_mk_right u x))
    rw [Finset.card_insert_of_notMem hnot,
      Finset.card_insert_of_notMem (fun h => hx (List.mem_toFinset.mp h)),
      List.toFinset_card_of_nodup hnd, List.length_cons]
    exact congrArg (· + 1 + 1) (card_edgesFrom hnd)

/-- **Insertion into a path is one edge and at most one swap.** Let `l ++ r` be a path without
repeated points, with `l` nonempty, and let `x` be a new point. Let `u` be the last point of
`l`. Inserting `x` between `l` and `r` adds the edge `s(u, x)`, which gives the spanning tree
`isTreeOn_insert_pendant`. If `r` is empty, this is the new path. Otherwise let `v` be the first
point of `r`: the swap removes the edge `s(u, v)` of the old path and adds `s(x, v)`, and the
result is the new path `l ++ x :: r`, a spanning tree by `isTreeOn_pathEdges`. -/
theorem oneSwapStep_insert {l r : List β} {x : β} (hnd : (l ++ r).Nodup) (hl : l ≠ [])
    (hx : x ∉ l ++ r) :
    OneSwapStep (l ++ r).toFinset (pathEdges (l ++ r)) x (pathEdges (l ++ x :: r)) := by
  obtain ⟨l₀, u, rfl⟩ := (List.eq_nil_or_concat' l).resolve_left hl
  have hu : u ∈ l₀ ++ [u] ++ r := by simp
  have hux : u ≠ x := fun h => hx (h ▸ hu)
  have hnd' : (l₀ ++ [u] ++ x :: r).Nodup := List.nodup_middle.mpr (List.nodup_cons.mpr ⟨hx, hnd⟩)
  have hV : (l₀ ++ [u] ++ x :: r).toFinset = insert x (l₀ ++ [u] ++ r).toFinset := by
    ext y
    simp only [List.mem_toFinset, Finset.mem_insert, List.mem_append, List.mem_cons]
    tauto
  refine ⟨u, List.mem_toFinset.mpr hu, isTreeOn_insert_pendant hnd hu hx, ?_,
    hV ▸ isTreeOn_pathEdges hnd' (by simp)⟩
  have hnew : pathEdges (l₀ ++ [u] ++ x :: r) =
      pathEdges (l₀ ++ [u]) ∪ insert s(u, x) (edgesFrom x r) := by
    rw [List.append_assoc, List.singleton_append, pathEdges_append_cons,
      edgesFrom_cons_of_ne hux]
  cases r with
  | nil =>
    left
    rw [hnew, List.append_nil]
    ext e
    simp
  | cons v r =>
    right
    simp only [List.append_assoc, List.singleton_append] at hnd hx hnew ⊢
    obtain ⟨-, hnd₂, hdisj⟩ := List.nodup_append.mp hnd
    obtain ⟨huv, hnd₃⟩ := List.nodup_cons.mp hnd₂
    have huv' : u ≠ v := fun h => huv (h ▸ List.mem_cons_self)
    have hxv : x ≠ v := fun h => hx (h ▸ by simp)
    have hv₀ : v ∉ l₀ := fun h => hdisj v h v (by simp) rfl
    have hold : pathEdges (l₀ ++ u :: v :: r) =
        pathEdges (l₀ ++ [u]) ∪ insert s(u, v) (edgesFrom v r) := by
      rw [pathEdges_append_cons, edgesFrom_cons_of_ne huv']
    have hA : s(u, v) ∉ pathEdges (l₀ ++ [u]) := fun h => by
      have := mem_of_mem_pathEdges h (Sym2.mem_mk_right u v)
      simp only [List.mem_append, List.mem_singleton] at this
      exact this.elim hv₀ huv'.symm
    have hB : s(u, v) ∉ edgesFrom v r :=
      fun h => huv (mem_of_mem_edgesFrom h (Sym2.mem_mk_left u v))
    have hxE : ∀ e ∈ pathEdges (l₀ ++ u :: v :: r), x ∉ e :=
      fun e he hxe => hx (mem_of_mem_pathEdges he hxe)
    refine ⟨s(u, v), by rw [hold]; simp, s(x, v), Sym2.mem_mk_left x v, ?_, ?_⟩
    · intro h
      rcases Finset.mem_insert.mp h with h | h
      · rcases Sym2.eq_iff.mp h with ⟨h₁, -⟩ | ⟨-, h₂⟩
        · exact hux h₁.symm
        · exact huv' h₂.symm
      · exact hxE _ h (Sym2.mem_mk_left x v)
    · rw [hnew, hold]
      have hne₁ : s(u, x) ≠ s(u, v) := fun h => by
        rcases Sym2.eq_iff.mp h with ⟨-, h⟩ | ⟨h, -⟩
        · exact hxv h
        · exact huv' h
      rw [edgesFrom_cons_of_ne hxv]
      ext e
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro (h | rfl | rfl | h)
        · exact Or.inr ⟨fun he => hA (he ▸ h), Or.inr (Or.inl h)⟩
        · exact Or.inr ⟨hne₁, Or.inl rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨fun he => hB (he ▸ h), Or.inr (Or.inr (Or.inr h))⟩
      · rintro (rfl | ⟨hne, rfl | h | rfl | h⟩)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl h
        · exact (hne rfl).elim
        · exact Or.inr (Or.inr (Or.inr h))

/-- The path through the distinct terminals, in the order of `xs.dedup`, is a Steiner tree of
`xs` without Steiner points. -/
def dedupPathTree (xs : List β) (hxs : xs ≠ []) : SteinerTree xs where
  vertices := xs.toFinset
  edges := pathEdges xs.dedup
  terminal_mem x hx := List.mem_toFinset.mpr hx
  isTreeOn := List.toFinset_dedup (l := xs) ▸
    isTreeOn_pathEdges (List.nodup_dedup xs) (by simpa [List.dedup_eq_nil] using hxs)

theorem nonempty_steinerTree {xs : List β} (hxs : xs ≠ []) : Nonempty (SteinerTree xs) :=
  ⟨dedupPathTree xs hxs⟩

section Steiner

variable [MetricSpace β]

/-- A lower bound for `OPT_ST`: a number `c` that is at most the cost of every Steiner tree of
the nonempty list `xs` is at most `steinerOpt xs`. -/
theorem le_steinerOpt {xs : List β} (hxs : xs ≠ []) {c : ℝ}
    (h : ∀ T : SteinerTree xs, c ≤ T.cost) : c ≤ steinerOpt xs :=
  haveI := nonempty_steinerTree hxs
  le_ciInf h

/-- **`OPT ≤ 2 * OPT_ST`.** A shortest tour `t` of the terminals `xs` (with their repetitions),
which exists since `xs` has finitely many orderings, is at most twice as long as `OPT_ST(xs)`:
it is at most as long as the tour of `SteinerTree.exists_tour`, hence at most twice the cost of
every Steiner tree. -/
theorem exists_tour_le_two_mul_steinerOpt (xs : List β) :
    ∃ t : List β, t.Perm xs ∧ (∀ t' : List β, t'.Perm xs → listCycleLength t ≤ listCycleLength t') ∧
      listCycleLength t ≤ 2 * steinerOpt xs := by
  obtain ⟨t, ht, hmin⟩ := Finset.exists_min_image xs.permutations.toFinset listCycleLength
    ⟨xs, List.mem_toFinset.mpr (List.mem_permutations.mpr (List.Perm.refl xs))⟩
  have ht' := List.mem_permutations.mp (List.mem_toFinset.mp ht)
  refine ⟨t, ht', fun t' ht'' => hmin t' (List.mem_toFinset.mpr (List.mem_permutations.mpr ht'')),
    ?_⟩
  by_cases hxs : xs = []
  · subst hxs
    obtain rfl := List.perm_nil.mp ht'
    rw [show listCycleLength ([] : List β) = 0 from rfl]
    linarith [steinerOpt_nonneg ([] : List β)]
  have h : ∀ T : SteinerTree xs, listCycleLength t / 2 ≤ T.cost := by
    intro T
    obtain ⟨t', ht'', hlen⟩ := T.exists_tour
    have := hmin t' (List.mem_toFinset.mpr (List.mem_permutations.mpr ht''))
    linarith
  linarith [le_steinerOpt hxs h]

end Steiner

end DeterministicInsertion
