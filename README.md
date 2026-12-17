# A Constant-Competitive Algorithm for Online Metric TSP: Lean formalization

This repository contains a Lean 4 formalization of the main results of the manuscript

> Jakub Tarnawski. *A Constant-Competitive Algorithm for Online Metric TSP.*

In *online metric TSP*, points of a metric space arrive one at a time. An algorithm
maintains a tour of all points received so far: each new point is inserted between
two consecutive points of the current tour, and the relative order of the earlier
points never changes. The paper gives the first constant-competitive algorithm for
this problem (Theorem 1.1). It is deterministic, runs in polynomial time, and keeps
its tour within a constant factor of the length of a shortest tour after every
arrival, in every metric space. The paper also shows that a constant competitive
ratio is possible in the array model with `n^(1+δ)` cells, for every fixed `δ > 0`
(Theorem 1.2), and it proves a conjecture of David and Schul: their bound on sums of
`β`-numbers of connected metric spaces holds without the doubling assumption
(Theorem 1.4). Finally, it shows that no online algorithm, not even a randomized one,
is better than `2`-competitive (Theorem 13.2).

The formalization covers the algorithms, the complete proofs of Theorems 1.1, 1.2,
1.4, and 13.2 with the same constants as in the paper, repeated requests, and polynomial
bounds on the number of bit operations of exact-arithmetic implementations of both
algorithms. The paper follows the formal proofs closely; its Appendix A describes the
formalization. Section, lemma, and theorem numbers below refer to the current version
of the paper.

## Building

The Lean toolchain (`leanprover/lean4:v4.35.0`) and Mathlib (`v4.35.0`) are pinned
in [lean-toolchain](./lean-toolchain) and [lakefile.toml](./lakefile.toml). With
[elan](https://github.com/leanprover/elan) installed, run

```sh
lake exe cache get   # download the prebuilt Mathlib
lake build
```

The library entry point is [DeterministicInsertion.lean](./DeterministicInsertion.lean),
and its declarations are in the namespace `DeterministicInsertion`. The files
[Challenge.lean](./Challenge.lean) and [Solution.lean](./Solution.lean) state and prove
the four main results in the namespace `OnlineTSP` (see below). Apart from the deliberate placeholder in
[Challenge.lean](./Challenge.lean), it contains no `sorry`; it declares no axioms and
does not use `native_decide`. To list the axioms that the main theorems depend on,
compile a file containing

```lean
import DeterministicInsertion
#print axioms DeterministicInsertion.deterministic_online_metric_tsp
#print axioms DeterministicInsertion.Extension.polynomial_array_online_tsp
#print axioms DeterministicInsertion.Extension.david_schul_explicit
#print axioms DeterministicInsertion.LowerBound.randomized_lower_bound
```

with `lake env lean <file>`. The output lists only the standard axioms `propext`,
`Classical.choice`, and `Quot.sound`.

## Statements for auditing

[Challenge.lean](./Challenge.lean) states the four main results using only Mathlib,
in a form that is short enough to audit; the last one is stated in two forms. The first is Theorem 1.1:

```lean
theorem exists_constant_competitive_online_tsp :
    ∃ C : ℝ, 0 < C ∧ C < 5 * 10 ^ 24 ∧
      ∃ A : ∀ {β : Type u} [MetricSpace β], List β → List β,
        (∀ {β : Type u} [MetricSpace β] (xs : List β) (x : β),
          ∃ l r, A xs = l ++ r ∧ A (xs ++ [x]) = l ++ x :: r) ∧
        (∀ {β : Type u} [MetricSpace β] (xs : List β), (A xs).Perm xs) ∧
        (∀ {β γ : Type u} [MetricSpace β] [MetricSpace γ] (f : β → γ) (xs : List β),
          (∀ a ∈ xs, ∀ b ∈ xs, dist (f a) (f b) = dist a b) → A (xs.map f) = (A xs).map f) ∧
        (∀ {β : Type u} [MetricSpace β] (xs t : List β), t.Perm xs →
          tourLength (A xs) ≤ C * tourLength t)
```

Here `A` maps the list of requests received so far, in order of arrival, to the
current tour (a list, read cyclically), and the same `A` must work in every metric
space. `tourLength` is the length of the closed tour, defined in
[Challenge.lean](./Challenge.lean). The four properties are:

1. **Legal insertions.** When a new request `x` arrives, the new tour is obtained from
   the previous tour by inserting `x` at one position.
2. **Every request is visited.** `A xs` is a permutation of `xs`, including repeated
   requests.
3. **Only distances are used.** Relabeling the requests by a map that preserves the
   distances between them relabels the tour in the same way. So the tour depends only
   on the order of arrival and on the distances between the requests, as for an online
   algorithm that learns only these distances.
4. **Constant competitive ratio.** The tour is at most `C` times as long as every tour
   through the same requests, and in particular a shortest one, with `C < 5 * 10^24`.

The second is Theorem 1.2, for the array model. Here `A n xs` is the content of the
array after the requests `xs`, for the horizon `n`, as a list of pairs (cell, request),
and `linearLength` is the length of the path through a list:

```lean
theorem exists_competitive_online_array {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧
      ∃ A : ∀ {β : Type u} [MetricSpace β], ℕ → List β → List (ℕ × β),
        (∀ {β : Type u} [MetricSpace β] (n : ℕ) (xs : List β) (x : β), xs.length < n →
          ∃ c : ℕ, c ∉ (A n xs).map Prod.fst ∧ (A n (xs ++ [x])).Perm ((c, x) :: A n xs)) ∧
        (∀ {β : Type u} [MetricSpace β] (n : ℕ) (xs : List β), 0 < n → xs.length ≤ n →
          (A n xs).Pairwise (fun a b => a.1 < b.1) ∧
            (∀ a ∈ A n xs, a.1 < ⌊(n : ℝ) ^ (1 + δ)⌋₊) ∧ ((A n xs).map Prod.snd).Perm xs) ∧
        (∀ {β γ : Type u} [MetricSpace β] [MetricSpace γ] (f : β → γ) (n : ℕ) (xs : List β),
          (∀ a ∈ xs, ∀ b ∈ xs, dist (f a) (f b) = dist a b) →
            A n (xs.map f) = (A n xs).map (fun a => (a.1, f a.2))) ∧
        (∀ {β : Type u} [MetricSpace β] (n : ℕ) (xs t : List β), 0 < n → xs.length ≤ n →
          t.Perm xs → linearLength ((A n xs).map Prod.snd) ≤ C * linearLength t)
```

The four properties say: every arrival writes the new request into one previously
empty cell and keeps all other entries; the cells are distinct, listed in increasing
order, and smaller than `⌊n^(1+δ)⌋`, and every request is stored exactly once; the
algorithm uses only distances; and the path through the occupied cells from left to
right is at most `C` times as long as every path through the same requests.

The third is Theorem 1.4. Here `betaSquared z s` is the square of the `β`-number of the
closed ball of center `z` and radius `s` (the supremum, over triples of points of the
ball, of the sum of the two shorter sides minus the longest side, divided by `s`), and
`μH[1]` is Mathlib's one-dimensional Hausdorff measure, which gives an interval its
length. The constant `C` is chosen before the space, so it depends only on `A` and `p`:

```lean
theorem david_schul_without_doubling {A p : ℝ} (hA : 1 ≤ A) (hp : 2 < p) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Y : Type u} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y],
        IsPreconnected (Set.univ : Set Y) →
        ∀ X : ℤ → Set Y, (∀ i, (X i).Pairwise fun z w => (2 : ℝ) ^ (-i) ≤ dist z w) →
          (∑' q : {q : ℤ × Y // q.2 ∈ X q.1},
            ENNReal.ofReal (betaSquared q.1.2 (A * (2 : ℝ) ^ (-q.1.1)) ^ (p / 2) *
              (A * (2 : ℝ) ^ (-q.1.1)))) ≤
            ENNReal.ofReal C * μH[1] (Set.univ : Set Y)
```

Theorem 13.2 is stated in two forms. A randomized online algorithm is a probability
distribution over deterministic online algorithms: a probability space `(Ω, μ)` and, for
every outcome `ω`, a function `A ω` with the properties 1–3 of the first theorem, such that
the length of the tour of `A ω` on every input is a measurable function of `ω`. The input
is fixed in advance, without knowledge of `ω`, and the cost is the expected length of the
tour. For every `m ≥ 4`, the first form gives an input of `2 m` distinct requests, with
all distances between them in `{1/2, 1, 3/2, 2}`, and a shortest tour `t` of
length `m`, on which the expected length is at least `2 - 3 / √m - 4 / m` times the length
of `t`:

```lean
theorem randomized_lower_bound {m : ℕ} (hm : 4 ≤ m)
    {Ω : Type v} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : Ω → ∀ {β : Type u} [MetricSpace β], List β → List β)
    (legal : ∀ (ω : Ω) {β : Type u} [MetricSpace β] (xs : List β) (x : β),
      ∃ l r, A ω xs = l ++ r ∧ A ω (xs ++ [x]) = l ++ x :: r)
    (perm : ∀ (ω : Ω) {β : Type u} [MetricSpace β] (xs : List β), (A ω xs).Perm xs)
    (only_distances : ∀ (ω : Ω) {β γ : Type u} [MetricSpace β] [MetricSpace γ] (f : β → γ)
      (xs : List β), (∀ a ∈ xs, ∀ b ∈ xs, dist (f a) (f b) = dist a b) →
        A ω (xs.map f) = (A ω xs).map f)
    (measurable : ∀ {β : Type u} [MetricSpace β] (xs : List β),
      Measurable fun ω => tourLength (A ω xs)) :
    ∃ (β : Type u) (_ : MetricSpace β) (xs t : List β), xs.length = 2 * m ∧ xs.Nodup ∧
      (∀ a ∈ xs, ∀ b ∈ xs, a ≠ b → dist a b ∈ ({1 / 2, 1, 3 / 2, 2} : Set ℝ)) ∧
      t.Perm xs ∧ tourLength t = m ∧
      (∀ t' : List β, t'.Perm xs → tourLength t ≤ tourLength t') ∧
      (2 - 3 / Real.sqrt m - 4 / m) * tourLength t ≤ ∫ ω, tourLength (A ω xs) ∂μ
```

The second form says that no randomized online algorithm is `C`-competitive for any
`C < 2`:

```lean
theorem no_randomized_competitive_below_two {C : ℝ} (hC : C < 2)
    {Ω : Type v} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : Ω → ∀ {β : Type u} [MetricSpace β], List β → List β)
    (legal : ∀ (ω : Ω) {β : Type u} [MetricSpace β] (xs : List β) (x : β),
      ∃ l r, A ω xs = l ++ r ∧ A ω (xs ++ [x]) = l ++ x :: r)
    (perm : ∀ (ω : Ω) {β : Type u} [MetricSpace β] (xs : List β), (A ω xs).Perm xs)
    (only_distances : ∀ (ω : Ω) {β γ : Type u} [MetricSpace β] [MetricSpace γ] (f : β → γ)
      (xs : List β), (∀ a ∈ xs, ∀ b ∈ xs, dist (f a) (f b) = dist a b) →
        A ω (xs.map f) = (A ω xs).map f)
    (measurable : ∀ {β : Type u} [MetricSpace β] (xs : List β),
      Measurable fun ω => tourLength (A ω xs)) :
    ∃ (β : Type u) (_ : MetricSpace β) (xs t : List β), t.Perm xs ∧
      C * tourLength t < ∫ ω, tourLength (A ω xs) ∂μ
```

[Solution.lean](./Solution.lean) proves the five statements from the development, with
the same definitions. For the first, the algorithm is `onlineTour`, and property 3 is
`onlineTour_map` in [Equivariance.lean](./DeterministicInsertion/Equivariance.lean).
For the second, the algorithm is `Extension.arrayLayout q` for an integer `q` with
`3 / q ≤ δ`; for the third, the constant is `Extension.davidSchulConstant`. The fourth and
fifth are `LowerBound.randomized_lower_bound` and `LowerBound.no_randomized_competitive_below_two`. The file
[comparator.json](./comparator.json) configures Lean's comparator, which checks that
`Solution` proves exactly the statements in `Challenge`, using only the axioms
`propext`, `Classical.choice`, and `Quot.sound`:

```sh
lake comparator --config comparator.json
```

The comparator builds the project in a `bwrap` sandbox (see `lake comparator --help`).
The file [formalization.yaml](./formalization.yaml) records metadata about the project,
such as its sources, licence, classification, and the use of AI, in the
[formalization.yaml](https://github.com/mathlib-initiative/formalization.yaml) format.

## Combined statement with the implementation

The statement of Theorem 1.1 above does not include the running time. The combined statement, with
the exact implementation and its bit-operation bound, is
`deterministic_online_metric_tsp` in
[AdaptiveBinary.lean](./DeterministicInsertion/AdaptiveBinary.lean):

```lean
theorem deterministic_online_metric_tsp :
    ∃ C : ℝ, 0 < C ∧ ∀ (β : Type*) [MetricSpace β] [DecidableEq β],
      ∃ A : List β → List β,
        (∀ xs x, ∃ l r, A xs = l ++ r ∧ A (xs ++ [x]) = l ++ x :: r) ∧
        (∀ xs, List.Perm (A xs) xs) ∧
        (∀ xs t, List.Perm t xs → listCycleLength (A xs) ≤ C * listCycleLength t) ∧
        (∀ (d : β → β → BinaryDistance) xs,
          (∀ a b, ((d a b).value : ℝ) = dist a b) → (∀ a b, 0 < (d a b).den) →
          adaptiveBinaryTour d xs = some (A xs)) ∧
        (∀ (d : β → β → BinaryDistance) xs B, (∀ a ∈ xs, ∀ b ∈ xs, (d a b).width ≤ B) →
          adaptivePrefixWork d xs ≤ xs.length * updatePolynomial xs.length B)
```

Here `A xs` is the tour (a list, read cyclically) that the algorithm maintains after
receiving the requests `xs`, in this order. The five conjuncts state the following.

1. **Legal insertions.** The tour for `xs ++ [x]` is obtained from the tour for `xs`
   by inserting `x` at one position.
2. **The tour visits every request.** `A xs` is a permutation of `xs`, including
   repeated requests.
3. **Competitive ratio.** The cyclic length of `A xs` is at most `C` times the cyclic
   length of every permutation of `xs`, and in particular of a shortest tour.
4. **Exact implementation.** If the distances are given as fractions of natural
   numbers (`BinaryDistance`), the executable implementation `adaptiveBinaryTour`
   with exact rational arithmetic returns exactly `A xs`. It computes the range of
   distance scales that it examines from the distances received with each request,
   so it needs no advance bound on the number of requests or on the distances.
5. **Polynomial running time.** If all numerators and denominators have at most `B`
   bits, the implementation performs at most `t * updatePolynomial t B` bit
   operations on the first `t` requests, in the schoolbook cost model of
   [BitCost.lean](./DeterministicInsertion/BitCost.lean). The polynomial
   `updatePolynomial t B = O(t^3 + t B^4)` also bounds the cost of every single
   insertion (`updateWork_polynomial`). This bounds the bit operations of the
   implemented rule; it is not a claim about the running time of compiled Lean code.

The constant is `competitiveConstant` in
[Competitive.lean](./DeterministicInsertion/Competitive.lean). It is defined exactly
as the constant `C` of Theorem 9.4 of the paper:

- `exceptionalConstant` = `3 + 18903 / ε`,
- `sourceConstant` = `(5/2) * exceptionalConstant + 18 + 24 * (30 + 8193 * exceptionalConstant)`,
- `competitiveConstant` = `1200 * (30 + 10001 * sourceConstant) + 1/2`,

where `ε = 10^-8` (defined in [Passages.lean](./DeterministicInsertion/Passages.lean)).
Numerically, `C < 4.47 * 10^24`.

Other useful entry points:

- `deterministic_insertion_competitive` in [Result.lean](./DeterministicInsertion/Result.lean):
  the competitive bound for the state of the algorithm on distinct requests
  (Theorem 9.4 of the paper).
- `onlineTour_legal`, `onlineTour_perm`, and `onlineTour_competitive` in
  [Online.lean](./DeterministicInsertion/Online.lean): legal insertions, preservation
  of the requests, and the competitive bound for every prefix of the requests,
  including repeated requests (Theorem 1.1 and Section 10 of the paper).
- `onlineTour_map` in [Equivariance.lean](./DeterministicInsertion/Equivariance.lean):
  the tour depends only on the distances between the requests.
- `adaptiveBinaryTour_eq` and `adaptive_prefix_work_polynomial` in
  [AdaptiveBinary.lean](./DeterministicInsertion/AdaptiveBinary.lean): the exact
  implementation and its bit-operation bound (Section 10 of the paper).

The geometric ingredients of the proof (the tour curve, the budget for exceptional
sites, the mistake budget, and the exit charges) are proved inside the development;
they are not hypotheses of the main theorem.

## Extensions

[DeterministicInsertion/Extensions.lean](./DeterministicInsertion/Extensions.lean)
imports the formalization of Theorems 1.2 and 1.4 (Sections 6.3, 11, and 12 of the
paper). The names in this section are in `DeterministicInsertion.Extension`, unless
stated otherwise.

| Result | Lean declaration |
|---|---|
| Lemmas 6.4 and 6.6 at a general precision `e` | `bend_price_drop_at` ([Bends.lean](./DeterministicInsertion/Bends.lean)), `chart_failure_drop_at` ([ChartFailures.lean](./DeterministicInsertion/ChartFailures.lean)), both in `DeterministicInsertion` |
| Theorem 6.10 and Lemmas 6.11–6.12: chart failures at precision `ε / 2^m`, with no upper bound on the levels | `chart_failure_weight_variable`, `sparse_chart_failures`, `shifted_enlargement` ([Precision.lean](./DeterministicInsertion/Extensions/Precision.lean)) |
| Theorem 1.2: polynomial-size online array, including rational implementation and polynomial bit work | `polynomial_array_online_tsp` ([ArrayResult.lean](./DeterministicInsertion/Extensions/ArrayResult.lean)) |
| Lemmas 11.1–11.2: ordered blocks and the weight of all children of disordered blocks | `ordered_slots` ([Grouped.lean](./DeterministicInsertion/Extensions/Grouped.lean)), `disordered_weight` ([Disorder.lean](./DeterministicInsertion/Extensions/Disorder.lean)) |
| Section 11.2 and Lemma 11.3: placement of a batch, which never moves a request | `groupedRouting` ([GroupedRouting.lean](./DeterministicInsertion/Extensions/GroupedRouting.lean)), `localSlot` ([Slots.lean](./DeterministicInsertion/Extensions/Slots.lean)), `Routing.cells_prefix` ([Routing.lean](./DeterministicInsertion/Extensions/Routing.lean)), `Snapshot.batchPlacements_extend` ([SnapshotBatch.lean](./DeterministicInsertion/Extensions/SnapshotBatch.lean)) |
| Lemma 11.4: overflow weight and the root-copy bound | `CopyBudget.overflow_bound` ([ArrayBudget.lean](./DeterministicInsertion/Extensions/ArrayBudget.lean)), `Routing.forest_overflow` ([CopyForest.lean](./DeterministicInsertion/Extensions/CopyForest.lean)) |
| Lemma 11.5: rearranging pieces | `Piece.delta_trans`, `Piece.delta_join`, `Piece.delta_permute` ([Pieces.lean](./DeterministicInsertion/Extensions/Pieces.lean)) |
| Proposition 11.6: one batch uses the prescribed cell range and has the claimed path cost | `grouped_batch_cells` ([GroupedRouting.lean](./DeterministicInsertion/Extensions/GroupedRouting.lean)), `grouped_batch_path_cost` ([OneBatch.lean](./DeterministicInsertion/Extensions/OneBatch.lean)), `Snapshot.batchRead_bound` ([SnapshotBatch.lean](./DeterministicInsertion/Extensions/SnapshotBatch.lean)) |
| Lemma 11.7 and the proof of Theorem 1.2: epochs, batches, total space and cost | `batch_capacity_sum`, `epoch_length_sum` ([Epochs.lean](./DeterministicInsertion/Extensions/Epochs.lean)), `scheduled_reservations_fit` ([ArrayTotals.lean](./DeterministicInsertion/Extensions/ArrayTotals.lean)), `arrayState_space`, `arrayState_competitive`, `arrayLayout_valid` ([ArrayCorrect.lean](./DeterministicInsertion/Extensions/ArrayCorrect.lean)) |
| Theorem 1.4: David–Schul without doubling, with the displayed constant | `david_schul_explicit`, `david_schul_without_doubling` ([DavidSchul.lean](./DeterministicInsertion/Extensions/DavidSchul.lean)) |
| Lemmas 12.1–12.3: charts bound minimum defects, finite sample tours, balls with large `β`-numbers | `ChartOn.minDefect_le`, `beta_level_weight` ([DavidSchul.lean](./DeterministicInsertion/Extensions/DavidSchul.lean)), `finite_sample_tour` ([FiniteSample.lean](./DeterministicInsertion/Extensions/FiniteSample.lean)) |

The David–Schul theorem uses Mathlib's normalization of one-dimensional
Hausdorff measure, and an `ENNReal` sum, so infinite measure and arbitrary
index sets are covered. It uses `betaSquared ^ (p / 2)` for `β^p`. The constant
of `david_schul_explicit` depends only on `A` and `p`, and both
`david_schul_without_doubling` of the development and the version in
[Challenge.lean](./Challenge.lean) choose the constant before the space and the
families `X i`. In the theorem of David and Schul, the constant also depends on the
doubling constant of the space.

The array theorem uses a known horizon `n` and zero-based cell numbers. Each
arrival writes exactly one previously empty cell, including repeated requests.
Every prefix fits in `⌊n^(1+δ)⌋` cells, and the path obtained by reading occupied
cells in order is within the stated constant factor of every offline permutation.
Relabeling requests without changing their distances preserves the cell numbers.

[SnapshotBatch.lean](./DeterministicInsertion/Extensions/SnapshotBatch.lean)
proves the batch bounds for the actual guide.
[ArrayExecutable.lean](./DeterministicInsertion/Extensions/ArrayExecutable.lean)
proves that `binaryArray` returns the same layout as the geometric allocator.
It maintains the guide on the visible prefix, computes its band from an unreduced
sum of rational distances, and finds grouped ancestors and cell numbers by
scanning recorded entries and copies. It does not compute the offline optimum.
[ArrayComplexity.lean](./DeterministicInsertion/Extensions/ArrayComplexity.lean)
bounds the searches, scans, and integer word sizes, and gives the explicit
schoolbook bit-work bound `arrayPolynomial q n B` for `B`-bit distance words.
The bound counts distance lookups, not the cost of an external distance oracle.
Run the exact-arithmetic regressions with `lake env lean ArrayTests.lean`.

## Lower bound

[DeterministicInsertion/LowerBound.lean](./DeterministicInsertion/LowerBound.lean)
imports the formalization of Theorem 13.2 (Section 13 of the paper). The names in this
section are in `DeterministicInsertion.LowerBound`. The development also derives that no
deterministic online algorithm is better than `2`-competitive
(`no_deterministic_competitive_below_two`), which contains the statement of
Proposition 13.1; the five-point proof of Proposition 13.1 is not formalized.

| Step of the proof of Theorem 13.2 | Lean declaration |
|---|---|
| The metric spaces `M_ρ` and equation (7) | `Point`, `Point.pos`, `Point.hub`, `d2`, `d2_triangle`, `d2_eq_cycDist_of_lt`, `hub_add_hub_le` ([Space.lean](./DeterministicInsertion/LowerBound/Space.lean)); `cycDist`, `cycDist_triangle` ([Cycle.lean](./DeterministicInsertion/LowerBound/Cycle.lean)) |
| The distances in `M_ρ` | `d2_vertex_vertex`, `d2_vertex_mid`, `d2_mid_mid`, `dist_mem` ([Space.lean](./DeterministicInsertion/LowerBound/Space.lean)) |
| The input and the optimum | `input`, `cycleTour`, `listCycleLength_cycleTour`, `le_listCycleLength` ([Space.lean](./DeterministicInsertion/LowerBound/Space.lean)) |
| The tour of a deterministic algorithm visits `V` in an order `π` that does not depend on `ρ` | `IsOnlineAlgorithm`, `tour_vertices_eq`, `filterMap_vertices_append`, `filterMap_input_eq` ([Result.lean](./DeterministicInsertion/LowerBound/Result.lean)) |
| Arcs, and the bound `2m - m/s - Y_ρ` | `path_bound`, `arc_bound`, `arc_bound_scaled`, `tour_bound` ([Arcs.lean](./DeterministicInsertion/LowerBound/Arcs.lean)) |
| Averaging `Y_ρ` over `ρ` | `card_near_le`, `card_close_eq`, `card_close_le`, `sum_cyclicClosePairs_le` ([Cycle.lean](./DeterministicInsertion/LowerBound/Cycle.lean)) |
| The average over `ρ` for a deterministic algorithm | `lower_bound_arith`, `sum_listCycleLength_ge` ([Result.lean](./DeterministicInsertion/LowerBound/Result.lean)) |
| Randomized algorithms; Proposition 13.1 | `randomized_lower_bound`, `no_randomized_competitive_below_two`, `no_deterministic_competitive_below_two` ([Result.lean](./DeterministicInsertion/LowerBound/Result.lean)) |

## Correspondence with the paper

The following table is Table 2 of the paper; Tables 3 and 4 are the tables in the
sections on extensions and on the lower bound above.

| Result in the paper | Lean declarations (file) |
|---|---|
| Algorithm, Lemma 3.1 | `State.insert`, `State.insert_legal` (Algorithm.lean) |
| Lemma 3.2 (invariants) | `Runs.hierarchy` (Algorithm.lean) |
| Lemmas 3.3 and 3.4, Corollary 3.5 | `LevelTree.climb_dist`, `LevelTree.up_priority`, `LevelTree.up_lt_lifts`, `LevelTree.up_mono` (LevelTree.lean); `LevelTree.ancestor_no_between` (ExitCharges.lean) |
| Lemma 2.5 (tour curve) | `walkFrom_dist`, `distanceVertex_eq`, `distanceVertex_edge`, `walkFrom_on_edge` (Walk.lean) |
| Lemmas 2.6 and 2.8 | `exists_ballPassage` (Passages.lean); `exists_localPassage` (Enlargement.lean); `cover_passage_cost` (Covers.lean) |
| Lemmas 2.7 and 2.9 | `walk_coverPrices` (Covers.lean); `walk_partitionPrices` (PartitionPrice.lean); `sum_rescaled_price_drops` (Prices.lean) |
| Section 5 (charts) | `ChartOn.same_side`, `ChartOn.agree_of_agree`, `ChartOn.bit_correct`, `ChartOn.parent_mono`, `ChartOn.single_child_on_side` (Charts.lean); `ChartOn.match_by_pair` (Orientation.lean); `DefectOn.chart_of_near_passage` (ChartFailures.lean); `BallPassage.visits_inner_ball`, `BallPassage.matched_step` (Passages.lean); `ChartOn.card_near_site` (Charges.lean) |
| Definition 6.1, Theorem 6.2 | `RegularAt` (Finish.lean); `OfflineTour.nonregular_separated_weight` (Offline.lean) |
| Lemmas 6.3, 6.4, 6.5, 6.6 and 6.7 | `near_start_weight`, `chart_failure_weight`, `chart_failure_drop_at` (ChartFailures.lean); `bend_weight`, `bend_price_drop_at` (Bends.lean); `coverPrice_passage_packets` (Enlargement.lean); `OfflineTour.empty_stretch_weight` (Offline.lean) |
| Corollary 6.8, Lemma 6.9 | `OfflineTour.exceptional_nets` (Competitive.lean); `enlargement` (Enlargement.lean) |
| Definitions 7.2 and 7.3, Lemma 7.4 | `nodeChart`, `Oriented`, `Good`, `Mistaken`, `nodeChart_matches`, `birth_chart_order` (Orientation.lean); `nodeChart_agrees_up` (ReadPassage.lean) |
| Lemma 7.5, Corollary 7.6, Lemmas 7.7 and 7.8 | `good_children_order`, `good_adjacent_pair`, `agree_child_of_agree_parent` (ExitOrder.lean); `LevelTree.up_chart_mono` (LevelTree.lean) |
| Proposition 7.10 (order preservation) | `three_paths_order` (ExitPaths.lean) |
| Lemmas 8.1 and 8.2 | `mistake_scale_small`, `exists_mistakeMark` (MistakeMarks.lean); `follow_inward` (ReadPassage.lean) |
| Lemmas 8.4, 8.5 and 8.6 | `marked_polygon_length` (Cost.lean); `neighbor_defect_step`, `anchored_defects_step` (Account.lean); `Healthy.insert`, `LedgerTrace.total_le`, `LedgerTrace.account_left` (Ledger.lean) |
| Theorem 8.7 (mistake budget) | `SelectedMarks.weight_le` (MistakeBudget.lean) |
| Lemmas 9.1, 9.2 and 9.3 | `bad_sites_weight` (BadLevels.lean); `RegularAt.middle_center` (Finish.lean); `exists_exitCharge` (ExitCharges.lean) |
| Theorem 9.4 | `frame_cycle_competitive` (Competitive.lean); `Runs.competitive` (Result.lean) |
| Theorem 1.1, Section 10 | `RunsWithCopies.competitive` (Repeats.lean); `onlineTour_competitive` (Online.lean); `onlineTour_map` (Equivariance.lean); `updateWork_polynomial` (BitCost.lean); `adaptiveBinaryTour_eq`, `adaptive_prefix_work_polynomial`, `deterministic_online_metric_tsp` (AdaptiveBinary.lean) |

## Differences in presentation

The paper follows the formal proofs closely, including all constants. It differs
in the following points of presentation.

- **The tour order.** The paper defines the tour order level by level (Section 3.1).
  The formalization represents it by *keys* (Section 10 of the paper): the key of a
  node is the word of tokens along its path from the root (`branchToken`), followed by
  an end token (`terminalToken`), and nodes are ordered lexicographically by their keys.
  The refinement property (Lemma 3.4) is proved for this order (`LevelTree.up_lt_lifts`,
  `LevelTree.up_mono`).
- **The tour curve.** The paper realizes a tour as a closed curve in the metric graph
  of the requests (Lemma 2.5). The formalization instead maps the requests into
  `S → ℝ` with the supremum norm, by the isometric embedding `x ↦ (d(x, z))_z` of
  Fréchet, and realizes the edge between consecutive points `a, b` by the curve
  `u ↦ (min (d(a, z) + u) (d(b, z) + d(a, b) - u))_z` for `0 ≤ u ≤ d(a, b)`
  ([Walk.lean](./DeterministicInsertion/Walk.lean)). This realization has the three
  properties of Lemma 2.5, which are the only properties of the curve that the
  analysis uses.
- **Measuring a curve at a given resolution.** The quantities `H_s` (the
  1-dimensional Hausdorff measure at scale `s`) and `Λ_s` (the length measured by
  inscribed polygons with pieces of diameter at most `s`) of Section 2.5 are
  formalized as `coverPrice` (covers by sets that carry an upper bound
  on their diameter, [Covers.lean](./DeterministicInsertion/Covers.lean)) and
  `partitionPrice` (finite sets of admissible time intervals that contain a chain
  from `0` to `L`, [PartitionPrice.lean](./DeterministicInsertion/PartitionPrice.lean)).
  Both formulations are equivalent to those of the paper.
- **Extensions.** Lemmas 6.4 and 6.6 are formalized with a general precision `e`, as
  stated in the paper, and Theorem 6.10 for every closed curve that is 1-Lipschitz and
  passes through the sites (`TourFrame`). In Section 11, the guide is analyzed with its
  own tour as the comparison tour, through the Fréchet embedding; the placement of a
  batch is defined from the current guide (`rebuildBatch`), as in Section 11.2, and
  Lemma 11.3 shows that this never moves a request. In Section 12, `β^p` is written as
  `(β^2)^(p/2)` and the sum is taken in `ENNReal`.

- **Lower bound.** In Section 13, the metric of `M_ρ` is defined by equation (7), with
  all distances doubled so that they are natural numbers (`d2`) and the points of the
  cycle `C_ρ` numbered by their positions `0, 1, …, 2m - 1`; the formalization checks that
  this is a metric with the distances listed in the proof. It averages over all
  permutations `ρ` of `Fin m`, and the bound on the length holds for every tour through
  the input (`tour_bound`).

## Terminology

| Paper | Lean |
|---|---|
| scale `r_j = (3/2)^j` | `scale j` |
| node: root, parent, arrival index, birth level, side | `LevelTree` fields `root`, `parent`, `age`, `birth`, `right` (`true` for the right side) |
| node `p` present at level `j` (`p ∈ N_j`) | `T.At j p` |
| `up_j(p)` and `anc_(j+n)(p)` for `p ∈ N_j` | `T.up j p` and `T.climb j n p` |
| tour order | lexicographic order of `T.key` |
| the algorithm after receiving distinct requests `xs` | `Runs xs s` (state `s`); with repeated requests, `RunsWithCopies` |
| `e`-chart of a set `Y` | `ChartOn f Y e` |
| tour curve | `walkFrom`, `OfflineTour.walk` |
| regular site | `RegularAt`, `OfflineTour.Regular` |
| oriented, good, and mistaken nodes | `Oriented`, `Good`, `Mistaken` |
| packing near anchors (Lemma 6.9) | `enlargement` |
| constants `C_exc`, `C_src`, `C` | `exceptionalConstant`, `sourceConstant`, `competitiveConstant` |

## License

Copyright 2026 Jakub Tarnawski. Licensed under the Apache License, Version 2.0; see
[LICENSE](./LICENSE).
