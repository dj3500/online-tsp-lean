module

public import DeterministicInsertion.Repeats
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Steiner trees, and tours of at most twice their cost

This file sets up the online Steiner tree problem of the paper (paragraph before `cor:steiner`)
and proves that a Steiner tree gives a tour of its terminals of at most twice its cost, so that
`OPT ≤ 2 * OPT_ST`.

## Definitions

* `edgeLength s(a, b) = dist a b`, and `edgeCost E` is the total length of a finite set `E` of
  edges (unordered pairs of points, `Sym2`).
* `edgeGraph V E` is the simple graph with vertex set `V`, a finite set of points of the metric
  space, in which two distinct points `u, v ∈ V` are adjacent if `s(u, v) ∈ E`.
* `IsTreeOn V E`: `E` is the edge set of a tree with vertex set `V`. Every edge of `E` joins two
  distinct points of `V`, and `edgeGraph V E` is a tree in the sense of Mathlib
  (`SimpleGraph.IsTree`: connected and acyclic). A *spanning tree* of the terminals is a tree
  whose vertex set is the set of terminals.
* `SteinerTree xs`: a *Steiner tree* of the terminals `xs`, that is, a finite set `P` of points
  of the metric space that contains every terminal, together with the edge set of a tree with
  vertex set `P`. The points of `P` that are not terminals are the *Steiner points*. Its cost
  `SteinerTree.cost` is the total length of its edges.
* `steinerOpt xs`, the infimum of the costs of the Steiner trees of `xs`. This is
  `OPT_ST(x_1, …, x_t)` of the paper. The terminals are a list, as the requests of the
  formalization: repeated terminals are allowed, and a terminal is in `P` however often it is
  repeated.
* `OneSwapStep V E x E'`: the change from a spanning tree `E` of `V` to `E'` upon the arrival of
  a new terminal `x` in online Steiner tree with one swap. One edge `s(u, x)` joins `x` to the
  old tree, and then at most one swap removes an edge and adds an edge incident to `x`; the
  intermediate graph and the result are spanning trees of `V` and `x`. Such a step adds at most
  two edges, both incident to `x` (`OneSwapStep.new_edges`).

## Doubling and shortcutting

The classical argument doubles every edge of the tree, follows an Euler tour of the doubled tree,
and shortcuts it to the terminals. We prove the same bound by insertions, which needs no Euler
tours and works for every connected graph (`exists_tour_of_connected`):

1. `exists_boundary_edge`: in a connected graph, a nonempty proper subset of the vertices is left
   by an edge.
2. `listCycleLength_insert_after`: inserting `b` right after `a` into a tour increases its
   length by at most `2 * dist a b` (the detour `a → b → c` instead of `a → c`).
3. `exists_insertion_tour`: starting from one vertex, insert the vertices of the graph one at a
   time, each `b` right after an earlier vertex `a` with `s(a, b) ∈ E` (step 1). The edges used
   are distinct, since the new endpoint `b` is new, so by step 2 the tour of all vertices has
   length at most twice the cost of the graph. (Inserting `b` right after `a` is the doubling of
   the edge `s(a, b)`, already shortcut.)
4. `SteinerTree.exists_tour`: dropping the Steiner points does not increase the length of a tour
   (`listCycleLength_expand_le`, by the triangle inequality), and writing each terminal as often
   as it is requested (`expand`) does not change it. This gives a tour of the terminals, with
   their repetitions, of length at most twice the cost of the Steiner tree.

The bound `OPT ≤ 2 * OPT_ST` itself (`exists_tour_le_two_mul_steinerOpt`) also needs a Steiner
tree to exist; it is proved in `PathTree`, with the path through the terminals.
-/

@[expose] public section

open Finset

namespace DeterministicInsertion

section Definitions

variable {β : Type*}

/-- The length `dist a b` of the edge `s(a, b)`. -/
noncomputable def edgeLength [PseudoMetricSpace β] : Sym2 β → ℝ :=
  Sym2.lift ⟨fun a b => dist a b, fun a b => dist_comm a b⟩

@[simp] theorem edgeLength_mk [PseudoMetricSpace β] (a b : β) :
    edgeLength s(a, b) = dist a b := rfl

theorem edgeLength_nonneg [PseudoMetricSpace β] (e : Sym2 β) : 0 ≤ edgeLength e := by
  induction e using Sym2.ind with
  | h a b => exact dist_nonneg

/-- The cost of a finite set of edges: the sum of their lengths. -/
noncomputable def edgeCost [PseudoMetricSpace β] (E : Finset (Sym2 β)) : ℝ :=
  ∑ e ∈ E, edgeLength e

theorem edgeCost_nonneg [PseudoMetricSpace β] (E : Finset (Sym2 β)) : 0 ≤ edgeCost E :=
  Finset.sum_nonneg fun e _ => edgeLength_nonneg e

theorem edgeCost_mono [PseudoMetricSpace β] {F E : Finset (Sym2 β)} (h : F ⊆ E) :
    edgeCost F ≤ edgeCost E :=
  Finset.sum_le_sum_of_subset_of_nonneg h fun e _ _ => edgeLength_nonneg e

/-- The simple graph with vertex set `V` whose edges are the pairs `s(u, v)` of distinct points
`u, v ∈ V` with `s(u, v) ∈ E`. -/
def edgeGraph (V : Finset β) (E : Finset (Sym2 β)) : SimpleGraph V where
  Adj u v := u ≠ v ∧ s(u.1, v.1) ∈ E
  symm := ⟨fun u _ h => ⟨h.1.symm, Sym2.eq_swap (a := u.1) ▸ h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem edgeGraph_adj {V : Finset β} {E : Finset (Sym2 β)} {u v : V} :
    (edgeGraph V E).Adj u v ↔ u ≠ v ∧ s(u.1, v.1) ∈ E := Iff.rfl

/-- `E` is the edge set of a tree with vertex set `V`: every edge of `E` joins two distinct
points of `V`, and the graph `edgeGraph V E` with vertex set `V` and edge set `E` is a tree
(`SimpleGraph.IsTree`: connected and acyclic). -/
structure IsTreeOn (V : Finset β) (E : Finset (Sym2 β)) : Prop where
  edge_mem : ∀ e ∈ E, ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ V
  isTree : (edgeGraph V E).IsTree

/-- If every edge of `E` joins two distinct points of `V`, then the edges of `edgeGraph V E`
are exactly the edges of `E`; in particular there are `E.card` of them. -/
theorem card_edgeSet_edgeGraph {V : Finset β} {E : Finset (Sym2 β)}
    (hE : ∀ e ∈ E, ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ V) :
    Nat.card (edgeGraph V E).edgeSet = E.card := by
  have himage : Sym2.map Subtype.val '' (edgeGraph V E).edgeSet = (E : Set (Sym2 β)) := by
    ext e
    constructor
    · rintro ⟨f, hf, rfl⟩
      induction f using Sym2.ind with
      | h a b => exact hf.2
    · intro he
      induction e using Sym2.ind with
      | h a b =>
        obtain ⟨hd, hm⟩ := hE _ he
        refine ⟨s(⟨a, hm a (Sym2.mem_mk_left a b)⟩, ⟨b, hm b (Sym2.mem_mk_right a b)⟩),
          ⟨fun hab => hd ?_, he⟩, rfl⟩
        simpa using congrArg Subtype.val hab
  rw [← Nat.card_image_of_injective (Sym2.map.injective Subtype.val_injective), himage]
  exact Nat.card_eq_finsetCard E

/-- A graph on a finite vertex set is a tree if and only if it is connected and has one edge
fewer than vertices (`SimpleGraph.isTree_iff_connected_and_card`). -/
theorem isTreeOn_iff {V : Finset β} {E : Finset (Sym2 β)}
    (hE : ∀ e ∈ E, ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ V) :
    IsTreeOn V E ↔ (edgeGraph V E).Connected ∧ E.card + 1 = V.card := by
  rw [← card_edgeSet_edgeGraph hE, ← Nat.card_eq_finsetCard V,
    ← SimpleGraph.isTree_iff_connected_and_card]
  exact ⟨fun h => h.isTree, fun h => ⟨hE, h⟩⟩

/-- A Steiner tree of the terminals `xs`: a finite set `vertices` of points of the space that
contains every terminal, and the edge set `edges` of a tree with vertex set `vertices`. The
vertices that are not terminals are the Steiner points. -/
structure SteinerTree (xs : List β) where
  vertices : Finset β
  edges : Finset (Sym2 β)
  terminal_mem : ∀ x ∈ xs, x ∈ vertices
  isTreeOn : IsTreeOn vertices edges

/-- The cost of a Steiner tree: the total length of its edges. -/
noncomputable def SteinerTree.cost [PseudoMetricSpace β] {xs : List β} (T : SteinerTree xs) : ℝ :=
  edgeCost T.edges

/-- `OPT_ST(xs)`: the infimum of the costs of the Steiner trees of the terminals `xs`, over all
finite sets of points of the space that contain the terminals and all trees with such a vertex
set. (As for every infimum of reals in Mathlib, it is `0` if there is no Steiner tree; there is
one as soon as `xs ≠ []`, by `nonempty_steinerTree` in `PathTree`.) -/
noncomputable def steinerOpt [PseudoMetricSpace β] (xs : List β) : ℝ :=
  ⨅ T : SteinerTree xs, T.cost

theorem steinerOpt_nonneg [PseudoMetricSpace β] (xs : List β) : 0 ≤ steinerOpt xs :=
  Real.iInf_nonneg fun T => edgeCost_nonneg T.edges

theorem steinerOpt_le [PseudoMetricSpace β] {xs : List β} (T : SteinerTree xs) :
    steinerOpt xs ≤ T.cost :=
  ciInf_le ⟨0, by rintro _ ⟨T, rfl⟩; exact edgeCost_nonneg T.edges⟩ T

/-- One arrival in online Steiner tree with at most one swap, as in the corollary
`cor:steiner`: the old spanning tree has vertex set `V` and edges `E`, the new terminal is `x`,
and the new tree has edges `E'`. First one edge `s(u, x)` joins `x` to a vertex `u ∈ V` of the
old tree, which gives a spanning tree of `insert x V`. Then at most one swap is performed: one
edge `f` of the old tree is removed and one edge `e` incident to `x`, which is not yet present,
is added. The result `E'` is a spanning tree of `insert x V`. -/
def OneSwapStep [DecidableEq β] (V : Finset β) (E : Finset (Sym2 β)) (x : β)
    (E' : Finset (Sym2 β)) : Prop :=
  ∃ u ∈ V, IsTreeOn (insert x V) (insert s(u, x) E) ∧
    (E' = insert s(u, x) E ∨
      ∃ f ∈ E, ∃ e, x ∈ e ∧ e ∉ insert s(u, x) E ∧ E' = insert e ((insert s(u, x) E).erase f)) ∧
    IsTreeOn (insert x V) E'

/-- **At most two new edges, both at the new terminal.** In a step of `OneSwapStep`, every edge
of the new tree that is not in the old tree is incident to the new terminal `x`, and there are at
most two such edges: the edge `s(u, x)` that joins `x` to the old tree, and the edge added by
the swap. (This is how we read the remark after `cor:steiner` that the algorithm has budget `2`,
counting the new edges per arrival, and that every swap involves the new terminal.) -/
theorem OneSwapStep.new_edges [DecidableEq β] {V : Finset β} {E E' : Finset (Sym2 β)} {x : β}
    (h : OneSwapStep V E x E') : (∀ e ∈ E', e ∉ E → x ∈ e) ∧ (E' \ E).card ≤ 2 := by
  obtain ⟨u, -, -, hE', -⟩ := h
  obtain ⟨e, hxe, hsub⟩ : ∃ e, x ∈ e ∧ E' \ E ⊆ {s(u, x), e} := by
    rcases hE' with rfl | ⟨f, -, e, hxe, -, rfl⟩
    · refine ⟨s(u, x), Sym2.mem_mk_right u x, fun g hg => ?_⟩
      simp only [Finset.mem_sdiff, Finset.mem_insert] at hg
      simp [hg.1.resolve_right hg.2]
    · refine ⟨e, hxe, fun g hg => ?_⟩
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase] at hg
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
  refine ⟨fun g hg hgE => ?_, (Finset.card_le_card hsub).trans Finset.card_le_two⟩
  rcases Finset.mem_insert.mp (hsub (Finset.mem_sdiff.mpr ⟨hg, hgE⟩)) with rfl | hg'
  · exact Sym2.mem_mk_right u x
  · rw [Finset.mem_singleton.mp hg']
    exact hxe

end Definitions

variable {β : Type*} [MetricSpace β]

/-- Inserting a point `b` right after `a` into a tour increases its length by at most
`2 * dist a b`: if `c` follows `a`, the detour `dist a b + dist b c - dist a c` is at most
`2 * dist a b` by the triangle inequality. -/
theorem listCycleLength_insert_after (l r : List β) (a b : β) :
    listCycleLength (l ++ a :: b :: r) ≤ listCycleLength (l ++ a :: r) + 2 * dist a b := by
  have hdef (c : β) : defect a b c ≤ 2 * dist a b := by
    unfold defect
    linarith [dist_triangle b a c, dist_comm a b]
  cases l with
  | nil =>
    have h := listCycleLength_insert_delta a b [] r
    simp only [List.nil_append, List.reverse_nil, List.headD_nil] at h ⊢
    linarith [hdef (r.headD a)]
  | cons p l =>
    have h := listCycleLength_insert_delta p b (l ++ [a]) r
    simp only [List.append_assoc, List.reverse_append, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.headD_cons, List.cons_append] at h ⊢
    linarith [hdef (r.headD p)]

omit [MetricSpace β] in
/-- In a connected graph, every nonempty list `L` of vertices that misses some vertex `w` is
left by an edge: some edge `s(a, b) ∈ E` joins a point `a ∈ L` to a point `b ∈ V` outside `L`.
Indeed, a walk from a point of `L` to `w` has a first step that leaves `L`. -/
theorem exists_boundary_edge {V : Finset β} {E : Finset (Sym2 β)}
    (hconn : (edgeGraph V E).Connected) {L : List β} (hne : L ≠ []) (hLV : ∀ y ∈ L, y ∈ V)
    {w : β} (hwV : w ∈ V) (hwL : w ∉ L) :
    ∃ a ∈ L, ∃ b ∈ V, b ∉ L ∧ s(a, b) ∈ E := by
  obtain ⟨a₀, L', rfl⟩ := List.exists_cons_of_ne_nil hne
  obtain ⟨p⟩ := hconn.preconnected ⟨a₀, hLV a₀ List.mem_cons_self⟩ ⟨w, hwV⟩
  obtain ⟨d, -, hdS, hdT⟩ :=
    p.exists_boundary_dart {v | v.1 ∈ a₀ :: L'} List.mem_cons_self hwL
  exact ⟨_, hdS, _, d.toProd.2.2, hdT, d.adj.2⟩

variable [DecidableEq β]

/-- The insertion tour of a connected graph, after `k` insertions: for `1 ≤ k ≤ |V|` there are
a tour `L` of `k` distinct points of `V` and a set `F ⊆ E` of edges between points of `L` such
that `L` is at most twice as long as the cost of `F`. Start with one vertex and no edge; while
`L` misses a vertex, take an edge `s(a, b) ∈ E` with `a ∈ L` and `b ∉ L`
(`exists_boundary_edge`), insert `b` right after `a`, and add `s(a, b)` to `F`. The tour grows
by at most `2 * dist a b` (`listCycleLength_insert_after`), and `F` by exactly `dist a b`, since
`s(a, b)` is not yet in `F`: its endpoint `b` is not in `L`. -/
theorem exists_insertion_tour {V : Finset β} {E : Finset (Sym2 β)}
    (hconn : (edgeGraph V E).Connected) {k : ℕ} (hk : 1 ≤ k) (hkV : k ≤ V.card) :
    ∃ (L : List β) (F : Finset (Sym2 β)), L.Nodup ∧ L.length = k ∧ (∀ y ∈ L, y ∈ V) ∧
      F ⊆ E ∧ (∀ e ∈ F, ∀ y ∈ e, y ∈ L) ∧ listCycleLength L ≤ 2 * edgeCost F := by
  induction k, hk using Nat.le_induction with
  | base =>
    obtain ⟨⟨v, hv⟩⟩ := hconn.nonempty
    refine ⟨[v], ∅, List.nodup_singleton v, rfl, by simpa using hv, Finset.empty_subset _,
      by simp, ?_⟩
    simp [listCycleLength, pathFrom, edgeCost]
  | succ k hk ih =>
    obtain ⟨L, F, hnd, hlen, hLV, hFE, hFL, hcost⟩ := ih (by omega)
    obtain ⟨w, hwV, hwL⟩ : ∃ w ∈ V, w ∉ L := by
      by_contra! h
      have h₁ := Finset.card_le_card (fun w hw => List.mem_toFinset.mpr (h w hw) : V ⊆ L.toFinset)
      have h₂ := List.toFinset_card_le L
      omega
    have hne : L ≠ [] := by rintro rfl; simp at hlen; omega
    obtain ⟨a, haL, b, hbV, hbL, hab⟩ := exists_boundary_edge hconn hne hLV hwV hwL
    obtain ⟨l, r, rfl⟩ := List.append_of_mem haL
    have hFab : s(a, b) ∉ F := fun h => hbL (hFL _ h b (Sym2.mem_mk_right a b))
    refine ⟨l ++ a :: b :: r, insert s(a, b) F, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [List.nodup_append] at hnd ⊢
      refine ⟨hnd.1, List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨fun hm => hbL
        (List.mem_append_right _ (List.mem_cons_of_mem _ hm)), (List.nodup_cons.mp hnd.2.1).2⟩⟩,
        ?_⟩
      · intro hm
        rcases List.mem_cons.mp hm with rfl | hm
        · exact hbL (List.mem_append_right _ List.mem_cons_self)
        · exact (List.nodup_cons.mp hnd.2.1).1 hm
      · intro x hx y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact hnd.2.2 x hx _ List.mem_cons_self
        rcases List.mem_cons.mp hy with rfl | hy
        · rintro rfl
          exact hbL (List.mem_append_left _ hx)
        · exact hnd.2.2 x hx y (List.mem_cons_of_mem _ hy)
    · simp only [List.length_append, List.length_cons] at hlen ⊢
      omega
    · intro y hy
      simp only [List.mem_append, List.mem_cons] at hy
      rcases hy with hy | rfl | rfl | hy
      · exact hLV y (List.mem_append_left _ hy)
      · exact hLV y (List.mem_append_right _ List.mem_cons_self)
      · exact hbV
      · exact hLV y (List.mem_append_right _ (List.mem_cons_of_mem _ hy))
    · exact Finset.insert_subset hab hFE
    · intro e he y hy
      rcases Finset.mem_insert.mp he with rfl | he
      · rcases Sym2.mem_iff.mp hy with rfl | rfl <;> simp
      · have := hFL e he y hy
        simp only [List.mem_append, List.mem_cons] at this ⊢
        tauto
    · have h₁ := listCycleLength_insert_after l r a b
      have h₂ : edgeCost (insert s(a, b) F) = dist a b + edgeCost F := by
        rw [edgeCost, Finset.sum_insert hFab, edgeLength_mk]
        rfl
      rw [h₂]
      linarith

/-- **Doubling and shortcutting, for connected graphs.** If the graph with vertex set `V` and
edges `E` is connected, then there is a tour that visits every point of `V` exactly once and is
at most twice as long as the total length of `E`: the insertion tour of
`exists_insertion_tour` after `|V|` insertions. -/
theorem exists_tour_of_connected {V : Finset β} {E : Finset (Sym2 β)}
    (hconn : (edgeGraph V E).Connected) :
    ∃ L : List β, L.Nodup ∧ (∀ y, y ∈ L ↔ y ∈ V) ∧ listCycleLength L ≤ 2 * edgeCost E := by
  have hV : 1 ≤ V.card := by
    obtain ⟨⟨v, hv⟩⟩ := hconn.nonempty
    exact Finset.card_pos.mpr ⟨v, hv⟩
  obtain ⟨L, F, hnd, hlen, hLV, hFE, -, hcost⟩ := exists_insertion_tour hconn hV le_rfl
  have hsub : L.toFinset ⊆ V := fun y hy => hLV y (List.mem_toFinset.mp hy)
  have heq : L.toFinset = V := Finset.eq_of_subset_of_card_le hsub
    (by rw [List.toFinset_card_of_nodup hnd, hlen])
  refine ⟨L, hnd, fun y => by rw [← heq, List.mem_toFinset], hcost.trans ?_⟩
  linarith [edgeCost_mono (β := β) hFE]

omit [MetricSpace β] in
/-- If `L` has no repeated points, then `expand xs L`, which writes every point `p` of `L` as
often as it occurs in `xs`, contains every point of `L` as often as `xs`, and no other point. -/
theorem count_expand_of_nodup (xs : List β) {L : List β} (hnd : L.Nodup) (y : β) :
    (expand xs L).count y = if y ∈ L then xs.count y else 0 := by
  induction L with
  | nil => simp [expand]
  | cons p L ih =>
    obtain ⟨hp, hnd⟩ := List.nodup_cons.mp hnd
    rw [expand_cons, List.count_append, ih hnd, List.count_replicate]
    by_cases hy : y = p
    · subst hy
      simp [hp]
    · have : ¬ (p == y) = true := by simpa using Ne.symm hy
      simp [this, hy]

omit [MetricSpace β] in
/-- If `L` has no repeated points and contains every point of `xs`, then `expand xs L` is a
permutation of `xs`: a tour of the requests `xs`, with their repetitions, in the order of `L`. -/
theorem expand_perm {xs L : List β} (hnd : L.Nodup) (hsub : ∀ x ∈ xs, x ∈ L) :
    (expand xs L).Perm xs := by
  rw [List.perm_iff_count]
  intro y
  rw [count_expand_of_nodup xs hnd y]
  split_ifs with hy
  · rfl
  · exact (List.count_eq_zero.mpr fun h => hy (hsub y h)).symm

omit [MetricSpace β] in
/-- The points of `L` that do not occur in `xs` disappear from `expand xs L`. -/
theorem expand_filter (xs L : List β) : expand xs L = expand xs (L.filter (· ∈ xs)) := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    by_cases hp : p ∈ xs
    · rw [List.filter_cons_of_pos (by simpa using hp), expand_cons, expand_cons, ih]
    · rw [List.filter_cons_of_neg (by simpa using hp), expand_cons, ih,
        List.count_eq_zero.mpr hp, List.replicate_zero, List.nil_append]

/-- **Shortcutting.** `expand xs L` is not longer than `L`: it visits the points of `L` that
occur in `xs`, in the order of `L`, which shortcuts the others (`listCycleLength_sublist`, by
the triangle inequality), and its repeated copies are at distance `0` from each other
(`listCycleLength_expand`). -/
theorem listCycleLength_expand_le (xs L : List β) :
    listCycleLength (expand xs L) ≤ listCycleLength L := by
  rw [expand_filter, listCycleLength_expand _ _ fun p hp => by
    simpa using (List.mem_filter.mp hp).2]
  exact listCycleLength_sublist List.filter_sublist

/-- **Doubling and shortcutting.** Every Steiner tree `T` of the terminals `xs` gives a tour of
the terminals, with their repetitions, of length at most twice the cost of `T`: the insertion
tour of all vertices of `T` (`exists_tour_of_connected`, as a tree is connected), shortcut to
the terminals and with each terminal written as often as it is requested
(`listCycleLength_expand_le`, `expand_perm`). -/
theorem SteinerTree.exists_tour {xs : List β} (T : SteinerTree xs) :
    ∃ t : List β, t.Perm xs ∧ listCycleLength t ≤ 2 * T.cost := by
  obtain ⟨L, hnd, hmem, hlen⟩ := exists_tour_of_connected T.isTreeOn.isTree.connected
  exact ⟨expand xs L, expand_perm hnd fun x hx => (hmem x).mpr (T.terminal_mem x hx),
    (listCycleLength_expand_le xs L).trans hlen⟩

end DeterministicInsertion
