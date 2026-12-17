module

public import DeterministicInsertion.PathVersion
public import DeterministicInsertion.PathTree

/-!
# Online Steiner tree with one swap

Corollary `cor:steiner` of the paper: there is a deterministic polynomial-time online algorithm
for online Steiner tree that maintains, after the arrival of `x_t`, a spanning tree of
`x_1, …, x_t` of cost at most `2C * OPT_ST(x_1, …, x_t)`. Upon every arrival it adds one edge at
the new terminal and performs at most one swap, and the edge added by the swap is also incident
to the new terminal. Moreover, the tree is always a path that starts at `x_1`.

The algorithm maintains the path of `PathVersion`, the tour `onlineTour xs` without the edge
that returns to `x_1`; the tree is the set `pathEdges (onlineTour xs)` of edges between
consecutive points of this path. Terminals may repeat, as requests do in the formalization. A
repeated terminal is already in the tree, and the tree does not change.

1. `distinctTour xs`: the tour without the copies of repeated requests, that is, the points of
   the state of the algorithm in tour order. It has no repeated points, it contains exactly the
   terminals, it begins with `x_1` (`Runs.root_head`), a repeated terminal does not change it,
   and a new terminal is inserted into it (`State.insert_legal`). The tour itself writes every
   point of `distinctTour xs` as often as it is requested (`onlineTour_eq_expand`), so it has
   the same edges (`pathEdges_onlineTour`, from `pathEdges_expand`).
2. `isTreeOn_onlineTour`: the tree is a spanning tree of the terminals, a path that starts at
   `x_1` (`isTreeOn_pathEdges`, `onlineTour_path_tree`).
3. `oneSwapStep_onlineTour`: a new terminal `x_t` is inserted into the path after a nonempty
   part of it, since `x_1` stays first. If it is inserted between two consecutive points `u, v`
   of the path, the tree gains the edge `s(u, x_t)` and then swaps `s(u, v)` for `s(x_t, v)`;
   if it is inserted in the gap that closes the tour, that is, at the end of the path, the tree
   gains one edge (`oneSwapStep_insert`).
4. `edgeCost_onlineTour_le_steinerOpt`: the cost of the tree is at most the length of the path
   (`edgeCost_pathEdges_le`), which is at most `C * OPT(x_1, …, x_t)`
   (`onlineTour_path_competitive`), and `OPT ≤ 2 * OPT_ST` by doubling and shortcutting
   (`exists_tour_le_two_mul_steinerOpt`).

`online_steiner_tree_one_swap` collects these facts, together with the exact rational
implementation and its polynomial bit cost: the tree is read off the list of the tour computed
by `adaptiveBinaryTour`, as in `deterministic_online_metric_tsp`.
-/

@[expose] public section

namespace DeterministicInsertion

variable {α : Type*} [MetricSpace α] [DecidableEq α]

/-- The tour of the algorithm without the copies of repeated requests: the points of its state,
in tour order (`[]` before the first arrival). -/
noncomputable def distinctTour (xs : List α) : List α :=
  (onlineCore xs).elim [] State.tour

omit [DecidableEq α] in
theorem RunsWithCopies.distinctTour_eq {xs ds : List α} {s : State α}
    (h : RunsWithCopies xs ds s) : distinctTour xs = s.tour := by
  unfold distinctTour
  rw [h.core]
  rfl

/-- The tour writes every point of `distinctTour xs` as often as it is requested. -/
theorem onlineTour_eq_expand (xs : List α) : onlineTour xs = expand xs (distinctTour xs) := by
  unfold onlineTour distinctTour
  cases onlineCore xs with
  | none => rfl
  | some s => rfl

/-- `distinctTour` has no repeated points: the points of the state are distinct. -/
theorem distinctTour_nodup (xs : List α) : (distinctTour xs).Nodup := by
  by_cases h : xs = []
  · subst h
    exact List.nodup_nil
  obtain ⟨ds, s, hs⟩ := RunsWithCopies.exists h
  rw [hs.distinctTour_eq]
  exact hs.distinct.perm.nodup_iff.mpr hs.distinct.nodup

/-- `distinctTour xs` consists of the requests `xs`. -/
theorem mem_distinctTour {xs : List α} {y : α} : y ∈ distinctTour xs ↔ y ∈ xs := by
  by_cases h : xs = []
  · subst h
    simp [distinctTour, onlineCore]
  obtain ⟨ds, s, hs⟩ := RunsWithCopies.exists h
  rw [hs.distinctTour_eq, hs.distinct.perm.mem_iff, hs.mem_support]

theorem toFinset_distinctTour (xs : List α) : (distinctTour xs).toFinset = xs.toFinset := by
  ext y
  simp only [List.mem_toFinset, mem_distinctTour]

/-- `distinctTour` begins with the first request (`Runs.root_head`). -/
theorem distinctTour_cons (x : α) (xs : List α) : ∃ r, distinctTour (x :: xs) = x :: r := by
  obtain ⟨ds, s, hs⟩ := RunsWithCopies.exists (List.cons_ne_nil x xs)
  have hfirst : s.first = x := by
    have h := hs.head_first
    simp only [List.head?_cons, Option.some.injEq] at h
    exact h.symm
  obtain ⟨rest, he⟩ := hs.distinct.root_head
  rw [hs.distinctTour_eq, State.tour, he, List.map_cons]
  exact ⟨_, by rw [← hfirst]; rfl⟩

/-- A repeated request does not change `distinctTour`. -/
theorem distinctTour_duplicate {xs : List α} {x : α} (hx : x ∈ xs) :
    distinctTour (xs ++ [x]) = distinctTour xs := by
  obtain ⟨ds, s, hs⟩ := RunsWithCopies.exists (List.ne_nil_of_mem hx)
  rw [(hs.duplicate ((hs.mem_support x).mpr hx)).distinctTour_eq, hs.distinctTour_eq]

/-- A new request is inserted into `distinctTour` (`State.insert_legal`). -/
theorem distinctTour_fresh {xs : List α} {x : α} (hxs : xs ≠ []) (hx : x ∉ xs) :
    ∃ l r, distinctTour xs = l ++ r ∧ distinctTour (xs ++ [x]) = l ++ x :: r := by
  obtain ⟨ds, s, hs⟩ := RunsWithCopies.exists hxs
  have hf : s.Fresh x := by
    intro p hp he
    have hm : p.point ∈ distinctTour xs := by
      rw [hs.distinctTour_eq]
      exact List.mem_map_of_mem hp
    exact hx (he ▸ mem_distinctTour.mp hm)
  rw [(hs.fresh hf).distinctTour_eq, hs.distinctTour_eq]
  exact s.insert_legal x hf

/-- The tree of the algorithm, the edges between consecutive points of its path, is the path
through `distinctTour xs`: the copies of a repeated request are not joined by edges. -/
theorem pathEdges_onlineTour (xs : List α) :
    pathEdges (onlineTour xs) = pathEdges (distinctTour xs) := by
  rw [onlineTour_eq_expand]
  exact pathEdges_expand xs fun p hp => mem_distinctTour.mp hp

/-- **The tree is a spanning tree of the terminals**, after every arrival
(`isTreeOn_pathEdges`). -/
theorem isTreeOn_onlineTour {xs : List α} (hxs : xs ≠ []) :
    IsTreeOn xs.toFinset (pathEdges (onlineTour xs)) := by
  rw [pathEdges_onlineTour, ← toFinset_distinctTour]
  refine isTreeOn_pathEdges (distinctTour_nodup xs) fun h => ?_
  obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil xs hxs
  rw [← mem_distinctTour, h] at hy
  exact List.not_mem_nil hy

/-- **The tree is a path that starts at the first terminal** `x`: it is the path through a list
`w` without repeated points that begins with `x` and consists of the terminals. -/
theorem onlineTour_path_tree (x : α) (xs : List α) :
    ∃ w : List α, w.Nodup ∧ w.head? = some x ∧ (∀ y, y ∈ w ↔ y ∈ x :: xs) ∧
      pathEdges (onlineTour (x :: xs)) = pathEdges w := by
  obtain ⟨r, hr⟩ := distinctTour_cons x xs
  exact ⟨distinctTour (x :: xs), distinctTour_nodup _, by rw [hr]; rfl,
    fun y => mem_distinctTour, pathEdges_onlineTour _⟩

/-- A repeated terminal does not change the tree. -/
theorem pathEdges_onlineTour_duplicate {xs : List α} {x : α} (hx : x ∈ xs) :
    pathEdges (onlineTour (xs ++ [x])) = pathEdges (onlineTour xs) := by
  rw [pathEdges_onlineTour, pathEdges_onlineTour, distinctTour_duplicate hx]

/-- **Upon the arrival of a new terminal, the tree changes by one edge at the new terminal and
at most one swap whose added edge is also incident to it** (`OneSwapStep`). The new terminal
`x` is inserted into `distinctTour xs = l ++ r` after a nonempty part `l`, because the first
terminal stays first (`distinctTour_cons`), and `oneSwapStep_insert` applies. -/
theorem oneSwapStep_onlineTour {xs : List α} {x : α} (hxs : xs ≠ []) (hx : x ∉ xs) :
    OneSwapStep xs.toFinset (pathEdges (onlineTour xs)) x (pathEdges (onlineTour (xs ++ [x]))) := by
  obtain ⟨l, r, hold, hnew⟩ := distinctTour_fresh hxs hx
  have hl : l ≠ [] := by
    rintro rfl
    obtain ⟨y, ys, rfl⟩ := List.exists_cons_of_ne_nil hxs
    obtain ⟨r', hr'⟩ := distinctTour_cons y (ys ++ [x])
    rw [List.cons_append, hr', List.nil_append, List.cons.injEq] at hnew
    exact hx (hnew.1 ▸ List.mem_cons_self)
  have hnd := distinctTour_nodup xs
  rw [hold] at hnd
  have hx' : x ∉ l ++ r := fun h => hx (mem_distinctTour.mp (hold ▸ h))
  rw [pathEdges_onlineTour, pathEdges_onlineTour, hold, hnew, ← toFinset_distinctTour, hold]
  exact oneSwapStep_insert hnd hl hx'

/-- Upon the arrival of a new terminal `x`, at most two edges are added to the tree, and both
are incident to `x` (`OneSwapStep.new_edges`). -/
theorem onlineTour_new_edges {xs : List α} {x : α} (hxs : xs ≠ []) (hx : x ∉ xs) :
    (∀ e ∈ pathEdges (onlineTour (xs ++ [x])), e ∉ pathEdges (onlineTour xs) → x ∈ e) ∧
      (pathEdges (onlineTour (xs ++ [x])) \ pathEdges (onlineTour xs)).card ≤ 2 :=
  (oneSwapStep_onlineTour hxs hx).new_edges

/-- **The cost of the tree is at most `2C * OPT_ST`.** The cost of the edges of the path is at
most its length (`edgeCost_pathEdges_le`), the path is at most `C` times as long as every tour
of the terminals (`onlineTour_path_competitive`), and some tour of the terminals is at most
twice as long as `OPT_ST` (`exists_tour_le_two_mul_steinerOpt`). -/
theorem edgeCost_onlineTour_le_steinerOpt (xs : List α) :
    edgeCost (pathEdges (onlineTour xs)) ≤ 2 * competitiveConstant * steinerOpt xs := by
  obtain ⟨t, ht, -, hlen⟩ := exists_tour_le_two_mul_steinerOpt xs
  have h₁ := edgeCost_pathEdges_le (onlineTour xs)
  have h₂ := onlineTour_path_competitive ht
  have h₃ := mul_le_mul_of_nonneg_left hlen competitiveConstant_pos.le
  linarith

/-- The same bound against every single Steiner tree `T` of the terminals. -/
theorem edgeCost_onlineTour_le {xs : List α} (T : SteinerTree xs) :
    edgeCost (pathEdges (onlineTour xs)) ≤ 2 * competitiveConstant * T.cost :=
  (edgeCost_onlineTour_le_steinerOpt xs).trans
    (mul_le_mul_of_nonneg_left (steinerOpt_le T) (by linarith [competitiveConstant_pos]))

/-- **Online Steiner tree with one swap** (corollary `cor:steiner`). There is a constant
`C < 5 * 10 ^ 24` (`competitiveConstant`, the constant of the main theorem) and, for every
metric space with decidable equality, a deterministic online algorithm `A` (`onlineTour`)
whose tree after the arrivals `xs` of the terminals is `pathEdges (A xs)`, the set of edges
between consecutive points of the path `A xs`, with the following properties.
1. After every arrival, the tree is a spanning tree of the terminals received so far.
2. The tree is a path that starts at the first terminal `x`: the path through a list of the
   distinct terminals without repetitions that begins with `x`.
3. Upon the arrival of a new terminal `x`, the tree changes by adding one edge `s(u, x)` that
   joins `x` to the old tree, which gives a spanning tree, and then performing at most one swap
   (removing one edge of the old tree and adding one new edge), whose added edge is also
   incident to `x`; the result is a spanning tree (`OneSwapStep`).
4. A repeated terminal does not change the tree.
5. The cost of the tree is at most `2C * OPT_ST`, where `OPT_ST = steinerOpt xs` is the
   infimum of the costs of all Steiner trees of the terminals.
6. The exact rational implementation `adaptiveBinaryTour` of `deterministic_online_metric_tsp`
   computes the path `A xs`, from which the tree is read off.
7. Its work after the arrivals `xs` (`adaptivePrefixWork`) is polynomial: at most
   `xs.length * updatePolynomial xs.length B` bit operations if all distances between terminals
   have numerators and denominators of at most `B` bits. -/
theorem online_steiner_tree_one_swap :
    ∃ C : ℝ, 0 < C ∧ C < 5 * 10 ^ 24 ∧ ∀ (β : Type*) [MetricSpace β] [DecidableEq β],
      ∃ A : List β → List β,
        (∀ xs, xs ≠ [] → IsTreeOn xs.toFinset (pathEdges (A xs))) ∧
        (∀ x xs, ∃ w : List β, w.Nodup ∧ w.head? = some x ∧ (∀ y, y ∈ w ↔ y ∈ x :: xs) ∧
          pathEdges (A (x :: xs)) = pathEdges w) ∧
        (∀ xs x, xs ≠ [] → x ∉ xs →
          OneSwapStep xs.toFinset (pathEdges (A xs)) x (pathEdges (A (xs ++ [x])))) ∧
        (∀ xs x, x ∈ xs → pathEdges (A (xs ++ [x])) = pathEdges (A xs)) ∧
        (∀ xs, edgeCost (pathEdges (A xs)) ≤ 2 * C * steinerOpt xs) ∧
        (∀ (d : β → β → BinaryDistance) xs,
          (∀ a b, ((d a b).value : ℝ) = dist a b) → (∀ a b, 0 < (d a b).den) →
          adaptiveBinaryTour d xs = some (A xs)) ∧
        (∀ (d : β → β → BinaryDistance) xs B, (∀ a ∈ xs, ∀ b ∈ xs, (d a b).width ≤ B) →
          adaptivePrefixWork d xs ≤ xs.length * updatePolynomial xs.length B) := by
  refine ⟨competitiveConstant, competitiveConstant_pos, competitiveConstant_lt_five, fun β _ _ => ?_⟩
  exact ⟨onlineTour, fun _ hxs => isTreeOn_onlineTour hxs, onlineTour_path_tree,
    fun _ _ hxs hx => oneSwapStep_onlineTour hxs hx,
    fun _ _ hx => pathEdges_onlineTour_duplicate hx,
    edgeCost_onlineTour_le_steinerOpt, adaptiveBinaryTour_eq, adaptive_prefix_work_polynomial⟩

end DeterministicInsertion
