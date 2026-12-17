# A Constant-Competitive Algorithm for Online Metric TSP: Lean formalization

This repository contains a Lean 4 formalization of all results of the paper

> Jakub Tarnawski. *A Constant-Competitive Algorithm for Online Metric TSP.*
> Hexagon [2612.03605v1](https://hexagonmath.org/2612.03605v1), 2026.

The paper is included in the directory [paper](./paper): the PDF
[online-tsp.pdf](./paper/online-tsp.pdf), its LaTeX source
[online-tsp.tex](./paper/online-tsp.tex), and the bibliography
[online-tsp.bib](./paper/online-tsp.bib).

In *online metric TSP*, points of a metric space arrive one at a time. An algorithm
maintains a tour of all points received so far: each new point is inserted between
two consecutive points of the current tour, and the relative order of the earlier
points never changes. The paper gives the first constant-competitive algorithm for
this problem (Theorem 1.1). It is deterministic, runs in polynomial time, and keeps
its tour within a constant factor of the length of a shortest tour after every
arrival, in every metric space. The paper also shows that a constant competitive
ratio is possible in the array model with `n^(1+δ)` cells, for every fixed `δ > 0`
(Theorem 1.2), and that `n^(1+o(1))` cells do not suffice, not even for randomized
algorithms (Theorem 7.3). It proves a conjecture of David and Schul: their bound on sums
of `β`-numbers of connected metric spaces holds without the doubling assumption
(Theorem 1.4), and so do two of their corollaries (Corollaries 6.11 and 6.13). Finally,
it shows that no online algorithm, not even a randomized one, is better than
`2`-competitive (Theorem 7.2).

The formalization covers all results of the paper, with the same constants: the
algorithms and the complete proofs of all theorems, propositions, lemmas, and
corollaries, including repeated requests; the mathematical claims made in remarks; and
bounds on the running time of implementations of both algorithms, in bit operations with
exact rational arithmetic and, for the algorithm of Theorem 1.1, in the unit-cost model.
The paper follows the formal proofs closely; its Appendix A summarizes the formalization, and the
tables below list the Lean declarations for all results of the paper.
Section, lemma, and theorem numbers below refer to the version of the paper in
[paper](./paper).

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
the main results in the namespace `OnlineTSP` (see below). Apart from the deliberate placeholders in
[Challenge.lean](./Challenge.lean), the project contains no `sorry`; it declares no axioms and
does not use `native_decide`. To list the axioms that the main theorems depend on,
compile a file containing

```lean
import DeterministicInsertion
#print axioms DeterministicInsertion.deterministic_online_metric_tsp
#print axioms DeterministicInsertion.Extension.polynomial_array_online_tsp
#print axioms DeterministicInsertion.Extension.david_schul_explicit
#print axioms DeterministicInsertion.LowerBound.randomized_lower_bound
#print axioms DeterministicInsertion.LowerBound.randomized_array_space_lower_bound
#print axioms DeterministicInsertion.deterministic_online_metric_tsp_unit_cost
#print axioms DeterministicInsertion.online_steiner_tree_one_swap
#print axioms DeterministicInsertion.Extension.bilateral_flatness_without_doubling
#print axioms DeterministicInsertion.Extension.ell_infty_nets_without_doubling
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

Theorem 7.2 is stated in two forms. A randomized online algorithm is a probability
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

The sixth theorem is Theorem 7.3: in the array model, not even a randomized algorithm is
`c`-competitive with `n ^ (1 + 1 / (32 c + 3))` cells, already for requests on the real line.
A randomized algorithm in the array model for the horizon `n` is a probability space `(Ω, μ)`
and, for every outcome `ω`, a function `A ω` from the requests received so far to the contents
of the array, with the first two properties of the second theorem (one write per arrival;
distinct cells in increasing order, every request stored once), with the cell bound
`n ^ (1 + 1 / (32 c + 3))`, such that the contents of the array on every input are a random
variable. The bad input consists of exactly `n` distinct requests, all in `[0, 1]`, and the
algorithm is compared with the optimum on the final array, after all `n` requests:

```lean
theorem randomized_array_space_lower_bound {c : ℝ} (hc : 1 ≤ c) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀,
      ∀ {Ω : Type v} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (A : Ω → List ℝ → List (ℕ × ℝ)),
        (∀ (ω : Ω) (xs : List ℝ) (x : ℝ), xs.length < n →
          ∃ k : ℕ, k ∉ (A ω xs).map Prod.fst ∧ (A ω (xs ++ [x])).Perm ((k, x) :: A ω xs)) →
        (∀ (ω : Ω) (xs : List ℝ), xs.length ≤ n →
          (A ω xs).Pairwise (fun a b => a.1 < b.1) ∧
          (∀ a ∈ A ω xs, (a.1 : ℝ) < (n : ℝ) ^ (1 + 1 / (32 * c + 3))) ∧
          ((A ω xs).map Prod.snd).Perm xs) →
        (∀ (xs : List ℝ) (L : List (ℕ × ℝ)), MeasurableSet {ω | A ω xs = L}) →
        ∃ xs t : List ℝ, xs.length = n ∧ xs.Nodup ∧ (∀ x ∈ xs, 0 ≤ x ∧ x ≤ 1) ∧ t.Perm xs ∧
          c * linearLength t < ∫ ω, linearLength ((A ω xs).map Prod.snd) ∂μ
```

When every prefix of the input is compared with its own optimum, the lower bound holds even if
the algorithm knows in advance that `0` and `1` are among the `n` requests, so that the optimum
of the whole input is `1`; this is `LowerBound.randomized_array_space_lower_bound_known_optimum`
in the development, which is not one of the compared statements.

[Solution.lean](./Solution.lean) proves the six statements from the development, with
the same definitions. For the first, the algorithm is `onlineTour`, and property 3 is
`onlineTour_map` in [Equivariance.lean](./DeterministicInsertion/Equivariance.lean).
For the second, the algorithm is `Extension.arrayLayout q` for an integer `q` with
`3 / q ≤ δ`; for the third, the constant is `Extension.davidSchulConstant`. The fourth and
fifth are `LowerBound.randomized_lower_bound` and `LowerBound.no_randomized_competitive_below_two`,
and the sixth is `LowerBound.randomized_array_space_lower_bound`. The file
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
   insertion (`updateWork_polynomial`); explicitly, the `t`-th insertion costs at most
   `5000 * (t^3 + t * B^4)` bit operations if the numerators and denominators of the
   distances between the first `t` requests have at most `B` bits
   (`arrivalCells_polynomial`). The count `adaptivePrefixWork` follows the code of
   `adaptiveBinaryStep`: arrival `i` is charged at `pairWidth`, the largest bit width
   of a distance between the requests received so far (the side rule compares a new
   distance with a stored one), and `step_operands` proves that every operand fits
   this width. The count includes the key comparisons and writing out the tour. This
   bounds the bit operations of the implemented rule; it is not a claim about the
   running time of compiled Lean code.

The constant is `competitiveConstant` in
[Competitive.lean](./DeterministicInsertion/Competitive.lean). It is defined exactly
as the constant `C` of Theorem 4.42 of the paper:

- `exceptionalConstant` = `3 + 18903 / ε`,
- `sourceConstant` = `(5/2) * exceptionalConstant + 18 + 24 * (30 + 8193 * exceptionalConstant)`,
- `competitiveConstant` = `1200 * (30 + 10001 * sourceConstant) + 1/2`,

where `ε = 10^-8` (defined in [Passages.lean](./DeterministicInsertion/Passages.lean)).
Numerically, `C < 4.47 * 10^24` (`competitiveConstant_lt` in
[ConstantValues.lean](./DeterministicInsertion/ConstantValues.lean), with the other values of
Table 2 of the paper).

Other useful entry points:

- `deterministic_insertion_competitive` in [Result.lean](./DeterministicInsertion/Result.lean):
  the competitive bound for the state of the algorithm on distinct requests
  (Theorem 4.42 of the paper).
- `onlineTour_legal`, `onlineTour_perm`, and `onlineTour_competitive` in
  [Online.lean](./DeterministicInsertion/Online.lean): legal insertions, preservation
  of the requests, and the competitive bound for every prefix of the requests,
  including repeated requests (Theorem 1.1 and Section 4.7 of the paper).
- `onlineTour_map` in [Equivariance.lean](./DeterministicInsertion/Equivariance.lean):
  the tour depends only on the distances between the requests.
- `adaptiveBinaryTour_eq` and `adaptive_prefix_work_polynomial` in
  [AdaptiveBinary.lean](./DeterministicInsertion/AdaptiveBinary.lean): the exact
  implementation and its bit-operation bound (Section 4.7 of the paper).
- `deterministic_online_metric_tsp_unit_cost` in
  [UnitResult.lean](./DeterministicInsertion/UnitResult.lean): an implementation with lists
  of children computes the same tours with at most `58 i` unit operations for the `i`-th
  request (Section 4.7 of the paper).
- `deterministic_online_metric_tsp_path` in
  [PathVersion.lean](./DeterministicInsertion/PathVersion.lean) and
  `online_steiner_tree_one_swap` in [OnlineSteiner.lean](./DeterministicInsertion/OnlineSteiner.lean):
  the path version of Theorem 1.1 and Corollary 1.3 (online Steiner tree with one swap).

The geometric ingredients of the proof (the tour curve, the budget for exceptional
sites, the mistake budget, and the exit charges) are proved inside the development;
they are not hypotheses of the main theorem.

## Extensions

[DeterministicInsertion/Extensions.lean](./DeterministicInsertion/Extensions.lean)
imports the formalization of Sections 5 and 6 of the paper: Theorems 1.2 and 1.4 and
Corollaries 6.11 and 6.13. The names in this section are in `DeterministicInsertion.Extension`, unless
stated otherwise.

| Result in this paper | Lean declaration(s) in `DeterministicInsertion.Extension` (file in `Extensions`) |
|---|---|
| Lemma 5.1 | `netPath_antitone`, `netList_eq_flatMap_groups`, `level_detours`, `disordered_large_detour`, `group_size_bound`, `disordered_group_weight`, `sum_level_drops`, `disordered_weight` ([Disorder.lean](./DeterministicInsertion/Extensions/Disorder.lean)) |
| Placement of a batch, Lemma 5.2 | `groupedRouting` ([GroupedRouting.lean](./DeterministicInsertion/Extensions/GroupedRouting.lean)); `localSlot` ([Slots.lean](./DeterministicInsertion/Extensions/Slots.lean)); `Routing.cells`, `Routing.cells_prefix` ([Routing.lean](./DeterministicInsertion/Extensions/Routing.lean)); `Snapshot.only_root_high` ([Snapshots.lean](./DeterministicInsertion/Extensions/Snapshots.lean)); `Snapshot.batchPlacements_extend` ([SnapshotBatch.lean](./DeterministicInsertion/Extensions/SnapshotBatch.lean)) |
| Lemmas 5.3 and 5.4 | `CopyBudget.overflow_bound` ([ArrayBudget.lean](./DeterministicInsertion/Extensions/ArrayBudget.lean)); `Routing.forest_overflow` ([CopyForest.lean](./DeterministicInsertion/Extensions/CopyForest.lean)); `Piece.delta_trans`, `Piece.delta_join`, `Piece.delta_permute` ([Pieces.lean](./DeterministicInsertion/Extensions/Pieces.lean)) |
| Proposition 5.5 | `grouped_batch_cells` ([GroupedRouting.lean](./DeterministicInsertion/Extensions/GroupedRouting.lean)); `grouped_batch_path_cost` ([OneBatch.lean](./DeterministicInsertion/Extensions/OneBatch.lean)); `Snapshot.batchRead_bound` ([SnapshotBatch.lean](./DeterministicInsertion/Extensions/SnapshotBatch.lean)) |
| Lemma 5.6 and Theorem 1.2 | `batch_capacity_sum`, `epoch_length_sum` ([Epochs.lean](./DeterministicInsertion/Extensions/Epochs.lean)); `scheduled_reservations_fit`, `arrival_order_fallback` ([ArrayTotals.lean](./DeterministicInsertion/Extensions/ArrayTotals.lean)); `rebuild_valid` ([ArrayStreamProof.lean](./DeterministicInsertion/Extensions/ArrayStreamProof.lean)); `arrayState_space`, `arrayState_competitive`, `arrayLayout_valid` ([ArrayCorrect.lean](./DeterministicInsertion/Extensions/ArrayCorrect.lean)); `arrayLayout_relabel` ([ArrayRelabel.lean](./DeterministicInsertion/Extensions/ArrayRelabel.lean)); `arrayLayout_single_write`, `polynomial_array_online_tsp` ([ArrayResult.lean](./DeterministicInsertion/Extensions/ArrayResult.lean)) |
| The running time and the constant `C_δ`, at the end of Section 5.4 | `binaryArray_eq` ([ArrayExecutable.lean](./DeterministicInsertion/Extensions/ArrayExecutable.lean)); `setupOps`, `streamStepOps` ([ArrayOps.lean](./DeterministicInsertion/Extensions/ArrayOps.lean)); `streamStepOps_le`, `arrayPrefixWork`, `arrayPrefixWork_polynomial`, `arrayPolynomial_le` ([ArrayCost.lean](./DeterministicInsertion/Extensions/ArrayCost.lean)); `arrayCutoff_bounds`, `arrayRatio_dominated`, `arrayRatio_parameter_bounds` ([ArrayConstants.lean](./DeterministicInsertion/Extensions/ArrayConstants.lean)) |

| Result in this paper | Lean declaration(s) in `DeterministicInsertion.Extension` (file in `Extensions`) |
|---|---|
| Theorem 6.1, Lemmas 6.2 and 6.3 | `chart_failure_weight_variable`, `sparse_chart_failures`, `shifted_enlargement` ([Precision.lean](./DeterministicInsertion/Extensions/Precision.lean)) |
| Lemmas 6.4, 6.5 and 6.6 | `ChartOn.minDefect_le`, `beta_level_weight` ([DavidSchul.lean](./DeterministicInsertion/Extensions/DavidSchul.lean)); `finite_sample_tour` ([FiniteSample.lean](./DeterministicInsertion/Extensions/FiniteSample.lean)) |
| Theorem 1.4 | `beta_finite_sum`, `david_schul_explicit`, `david_schul_without_doubling` ([DavidSchul.lean](./DeterministicInsertion/Extensions/DavidSchul.lean)) |
| Lemmas 6.7, 6.8 and 6.9 | `Irregular`, `irregular_weight_variable` ([Irregular.lean](./DeterministicInsertion/Extensions/Irregular.lean)); `bilateralAlpha`, `half_le_bilateralAlpha`, `bilateralAlpha_le_of_chart`, `bilateralAlpha_le_of_transfer`, `bilateralAlpha_le_of_regular` ([BilateralAlpha.lean](./DeterministicInsertion/Extensions/BilateralAlpha.lean)) |
| Lemma 6.10, Corollary 6.11 | `exists_sample_walk`, `short_steps_near_vertex` ([SampleWalk.lean](./DeterministicInsertion/Extensions/SampleWalk.lean)); `bilateralAlpha_le_sample`, `alpha_level_weight`, `alpha_finite_sum`, `bilateral_flatness_explicit`, `bilateral_flatness_without_doubling` ([BilateralFlatness.lean](./DeterministicInsertion/Extensions/BilateralFlatness.lean)) |
| Lemma 6.12, Corollary 6.13 | `IsGeodesic`, `netBeta`, `exists_geodesic_near_chart`, `netBeta_mul_le_of_chart` ([LinftyCharts.lean](./DeterministicInsertion/Extensions/LinftyCharts.lean)); `separated_finite`, `chartFailure_of_netBeta`, `net_beta_level_weight`, `net_beta_explicit`, `ell_infty_nets_without_doubling` ([LinftyNets.lean](./DeterministicInsertion/Extensions/LinftyNets.lean)) |
| The growth of the constants of Theorem 1.4, Corollary 6.11 | `davidSchulConstant_growth`, `alphaConstant_growth` ([ConstantGrowth.lean](./DeterministicInsertion/Extensions/ConstantGrowth.lean)) |
| Theorems 1.1, 1.2 and 1.4, as stated in `Challenge.lean` | `OnlineTSP.exists_constant_competitive_online_tsp`, `OnlineTSP.exists_competitive_online_array`, `OnlineTSP.david_schul_without_doubling` (`Solution.lean`) |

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
[ArrayOps.lean](./DeterministicInsertion/Extensions/ArrayOps.lean) defines the number of
operations of the implementation step by step along its code, including the computation of the
cutoff and of the parameters and writing out the array after every arrival;
[ArrayComplexity.lean](./DeterministicInsertion/Extensions/ArrayComplexity.lean) bounds the
integer word sizes, and [ArrayCost.lean](./DeterministicInsertion/Extensions/ArrayCost.lean)
gives the explicit schoolbook bit-work bound `arrayPolynomial q n B` for `B`-bit distance words,
of degree 7 in `n` and 4 in `B` (`arrayPolynomial_le`). The bound counts distance lookups, not the
cost of an external distance oracle. [ArrayConstants.lean](./DeterministicInsertion/Extensions/ArrayConstants.lean)
proves `exp (28/5 q^2) ≤ n₀ ≤ exp (15 q^2)` for the cutoff and
`exp (50/δ^2) ≤ C_δ ≤ exp (144/δ^2)` for `δ ≤ 1`, where `q = ⌈3/δ⌉`.
Run the exact-arithmetic regressions with `lake env lean ArrayTests.lean`.

## Lower bounds

[DeterministicInsertion/LowerBound.lean](./DeterministicInsertion/LowerBound.lean)
imports the formalization of Section 7 of the paper: the five-point proof of Proposition 7.1,
Theorem 7.2 and its versions in the array model, and Theorem 7.3. The names in this section are
in `DeterministicInsertion.LowerBound`. The development also derives from Theorem 7.2 that no
deterministic online algorithm is better than `2`-competitive
(`no_deterministic_competitive_below_two`).

| Result, or step of the proof of Theorem 7.2 | Lean declaration(s) in `DeterministicInsertion.LowerBound` (file in `LowerBound`) |
|---|---|
| The metric spaces `M_ρ` and equation (8) | `Point`, `Point.pos`, `Point.hub`, `d2`, `d2_triangle`, `d2_eq_cycDist_of_lt`, `hub_add_hub_le` ([Space.lean](./DeterministicInsertion/LowerBound/Space.lean)); `cycDist`, `cycDist_triangle` ([Cycle.lean](./DeterministicInsertion/LowerBound/Cycle.lean)) |
| The distances in `M_ρ` | `d2_vertex_vertex`, `d2_vertex_mid`, `d2_mid_mid`, `dist_mem` ([Space.lean](./DeterministicInsertion/LowerBound/Space.lean)) |
| The input and the optimum | `input`, `cycleTour`, `listCycleLength_cycleTour`, `le_listCycleLength` ([Space.lean](./DeterministicInsertion/LowerBound/Space.lean)) |
| The tour of a deterministic algorithm visits `V` in an order `π` that does not depend on `ρ` | `IsOnlineAlgorithm`, `tour_vertices_eq`, `filterMap_vertices_append`, `filterMap_input_eq` ([Result.lean](./DeterministicInsertion/LowerBound/Result.lean)) |
| Arcs, and the bound `2m-m/s-Y_ρ` | `path_bound`, `arc_bound`, `arc_bound_scaled`, `tour_bound` ([Arcs.lean](./DeterministicInsertion/LowerBound/Arcs.lean)) |
| Averaging `Y_ρ` over `ρ` | `card_near_le`, `card_close_eq`, `card_close_le`, `sum_cyclicClosePairs_le` ([Cycle.lean](./DeterministicInsertion/LowerBound/Cycle.lean)) |
| The average over `ρ` for a deterministic algorithm | `lower_bound_arith`, `sum_listCycleLength_ge` ([Result.lean](./DeterministicInsertion/LowerBound/Result.lean)) |
| Randomized algorithms; Proposition 7.1 | `randomized_lower_bound`, `no_randomized_competitive_below_two`, `no_deterministic_competitive_below_two` ([Result.lean](./DeterministicInsertion/LowerBound/Result.lean)) |
| The proof of Proposition 7.1 | `five_point_lower_bound`, `no_deterministic_competitive_below_five_fourths` ([FivePoint.lean](./DeterministicInsertion/LowerBound/FivePoint.lean)) |
| The array model, after the proof of Theorem 7.2 | `IsArrayAlgorithm`, `IsArrayAlgorithm.isOnlineAlgorithm` ([ArrayModel.lean](./DeterministicInsertion/LowerBound/ArrayModel.lean)); `randomized_array_lower_bound`, `randomized_array_path_lower_bound`, `no_randomized_array_competitive_below_two`, `no_randomized_array_path_competitive_below_two` ([ArrayModelBound.lean](./DeterministicInsertion/LowerBound/ArrayModelBound.lean)) |
| Theorem 7.2, as stated in `Challenge.lean` | `OnlineTSP.randomized_lower_bound`, `OnlineTSP.no_randomized_competitive_below_two` |

| Step of the proof of Theorem 7.3 | Lean declaration(s) in `DeterministicInsertion.LowerBound.ArraySpace` (file in `LowerBound/ArraySpace`) |
|---|---|
| Layouts, gaps, and equation (9) | `gapSum`, `spaceLinearLength_le_of_sorted`, `countP_sub_one_le_gapSum`, `gapSum_le_countP_sub_one`, `gapSum_filter_le` ([Gaps.lean](./DeterministicInsertion/LowerBound/ArraySpace/Gaps.lean)); `WritesOnce`, `largeInd`, `mul_gapSum_largeInd_le` ([Algorithms.lean](./DeterministicInsertion/LowerBound/ArraySpace/Algorithms.lean)) |
| Randomized algorithms and expectations | `IsRandomArrayAlg`, `IsRandomArrayAlg.integrable_comp`, `expect`, `expect_mono` ([Algorithms.lean](./DeterministicInsertion/LowerBound/ArraySpace/Algorithms.lean)) |
| The input: grids, stages, and epochs | `grid`, `grid_subset`, `stagePoints`, `stagePoints_perm_grid`, `stagePoints_sep`, `cur`, `endStage`, `epochScale`, `epochInput`, `epochInput_bounds`, `nodup_epochInput` ([Input.lean](./DeterministicInsertion/LowerBound/ArraySpace/Input.lean)); `nodup_stage` ([Epoch.lean](./DeterministicInsertion/LowerBound/ArraySpace/Epoch.lean)) |
| Step 1 | `expect_cost_le`, `mixed_le_gapLen`, `expect_mixed_le` ([Epoch.lean](./DeterministicInsertion/LowerBound/ArraySpace/Epoch.lean)) |
| Step 2 | `countP_cur`, `cur_le_kinds`, `smallCCInd_le` ([Epoch.lean](./DeterministicInsertion/LowerBound/ArraySpace/Epoch.lean)) |
| Step 3 | `pairwise_sep`, `chain_bound`, `stage_pointwise`, `expect_stage_step`, `exists_endStage` ([Epoch.lean](./DeterministicInsertion/LowerBound/ArraySpace/Epoch.lean)) |
| Step 4 | `epoch_pointwise`, `expect_epoch_step` ([Epoch.lean](./DeterministicInsertion/LowerBound/ArraySpace/Epoch.lean)) |
| All epochs; the parameters equation (10) | `epochInput_spec`, `not_competitive`, `paramK`, `paramB`, `paramH`, `params_spec`, `randomized_array_space_lower_bound_prefix` ([Result.lean](./DeterministicInsertion/LowerBound/ArraySpace/Result.lean)) |
| Padding; the remark after Theorem 7.3 on a known optimum | `dist_le_spaceLinearLength`, `spaceLinearLength_le_append`, `exists_padding`, `randomized_array_space_lower_bound_known_optimum` ([Padding.lean](./DeterministicInsertion/LowerBound/ArraySpace/Padding.lean)) |
| Theorem 7.3 | `DeterministicInsertion.LowerBound.randomized_array_space_lower_bound` ([Padding.lean](./DeterministicInsertion/LowerBound/ArraySpace/Padding.lean)); `OnlineTSP.randomized_array_space_lower_bound` in `Challenge.lean` |

## Correspondence with the paper

The following tables list the Lean declarations for the results of Sections 1 to 4 of the paper;
the tables in the sections on extensions and on lower bounds above cover Sections 5 to 7. Appendix A
of the paper summarizes the formalization, and its Table 3 lists the main results.

| Result in this paper | Lean declaration(s) (file) |
|---|---|
| Lemma 2.3 (geometric sums) | `sum_scale_range`, `sum_scale_at_most`, `sum_scale_below`, `sum_scale_shifted_weight` ([Prices.lean](./DeterministicInsertion/Prices.lean)) |
| Lemma 2.5 (tour curve) | `walkFrom_dist`, `distanceVertex_eq`, `distanceVertex_edge`, `walkFrom_on_edge` ([Walk.lean](./DeterministicInsertion/Walk.lean)) |
| Lemmas 2.6 and 2.8 | `exists_ballPassage` ([Passages.lean](./DeterministicInsertion/Passages.lean)); `exists_localPassage` ([Enlargement.lean](./DeterministicInsertion/Enlargement.lean)); `cover_passage_cost` ([Covers.lean](./DeterministicInsertion/Covers.lean)) |
| Lemmas 2.7 and 2.9 | `walk_coverPrices` ([Covers.lean](./DeterministicInsertion/Covers.lean)); `walk_partitionPrices` ([PartitionPrice.lean](./DeterministicInsertion/PartitionPrice.lean)); `sum_rescaled_price_drops` ([Prices.lean](./DeterministicInsertion/Prices.lean)) |
| Algorithm, Lemma 3.1 | `State.insert`, `State.insert_legal` ([Algorithm.lean](./DeterministicInsertion/Algorithm.lean)) |
| Lemma 3.2 (invariants) | `Runs.hierarchy` ([Algorithm.lean](./DeterministicInsertion/Algorithm.lean)) |
| Lemmas 3.3 and 3.4, Corollary 3.5 | `LevelTree.climb_dist`, `LevelTree.up_priority`, `LevelTree.up_lt_lifts`, `LevelTree.up_mono` ([LevelTree.lean](./DeterministicInsertion/LevelTree.lean)); `LevelTree.ancestor_no_between` ([ExitCharges.lean](./DeterministicInsertion/ExitCharges.lean)) |
| Remark 3.6 and the arguments of Section 3.3 | `SideTree.correctSide_child`, `SideTree.blocks_ordered`, `LevelTree.blocks_ordered_of_priority`, `SideTree.children_opposite`, `SideTree.level_sorted`, `line_same_side` ([Line/Order.lean](./DeterministicInsertion/Line/Order.lean)); `Runs.sorted_of_leftmost`, `Runs.sorted_of_rightmost`, `onlineTour_sorted_of_leftmost`, `RunsMod.sorted` ([Line/Tours.lean](./DeterministicInsertion/Line/Tours.lean)) |
| Theorem 1.1, Section 4.7 | `RunsWithCopies.competitive` ([Repeats.lean](./DeterministicInsertion/Repeats.lean)); `onlineTour_competitive` ([Online.lean](./DeterministicInsertion/Online.lean)); `onlineTour_map` ([Equivariance.lean](./DeterministicInsertion/Equivariance.lean)); `updateWork_polynomial` ([BitCost.lean](./DeterministicInsertion/BitCost.lean)); `adaptiveBinaryTour_eq`, `arrivalCells_polynomial`, `adaptive_prefix_work_polynomial`, `deterministic_online_metric_tsp` ([AdaptiveBinary.lean](./DeterministicInsertion/AdaptiveBinary.lean)) |
| The unit-cost bound in Section 4.7 | `TourTree.WF.entries_pairwise` ([TourTree.lean](./DeterministicInsertion/TourTree.lean)); `unitTour` ([UnitCost.lean](./DeterministicInsertion/UnitCost.lean)); `State.select_eq_of_least`, `unitTour_eq`, `unitOps_le`, `unitWork_le`, `deterministic_online_metric_tsp_unit_cost` ([UnitResult.lean](./DeterministicInsertion/UnitResult.lean)) |
| The values in Table 2 | `exceptionalConstant_lt`, `sourceConstant_lt`, `competitiveConstant_lt` ([ConstantValues.lean](./DeterministicInsertion/ConstantValues.lean)) |
| The path version of Theorem 1.1; Corollary 1.3 | `onlineTour_cons`, `deterministic_online_metric_tsp_path` ([PathVersion.lean](./DeterministicInsertion/PathVersion.lean)); `steinerOpt`, `SteinerTree.exists_tour`, `OneSwapStep.new_edges` ([SteinerTree.lean](./DeterministicInsertion/SteinerTree.lean)); `oneSwapStep_insert`, `exists_tour_le_two_mul_steinerOpt` ([PathTree.lean](./DeterministicInsertion/PathTree.lean)); `online_steiner_tree_one_swap` ([OnlineSteiner.lean](./DeterministicInsertion/OnlineSteiner.lean)) |

| Result in this paper | Lean declaration(s) (file) |
|---|---|
| Section 4.2 (charts) | `ChartOn.same_side`, `ChartOn.agree_of_agree`, `ChartOn.bit_correct`, `ChartOn.parent_mono`, `ChartOn.single_child_on_side` ([Charts.lean](./DeterministicInsertion/Charts.lean)); `ChartOn.match_by_pair` ([Orientation.lean](./DeterministicInsertion/Orientation.lean)); `DefectOn.chart_of_near_passage` ([ChartFailures.lean](./DeterministicInsertion/ChartFailures.lean)); `BallPassage.visits_inner_ball` ([Passages.lean](./DeterministicInsertion/Passages.lean)) |
| Definition 4.11, Theorem 4.12 | `RegularAt` ([Finish.lean](./DeterministicInsertion/Finish.lean)); `OfflineTour.nonregular_separated_weight` ([Offline.lean](./DeterministicInsertion/Offline.lean)) |
| Lemmas 4.13, 4.14, 4.15, 4.16 and 4.17 | `near_start_weight`, `chart_failure_weight`, `chart_failure_drop_at` ([ChartFailures.lean](./DeterministicInsertion/ChartFailures.lean)); `bend_weight`, `bend_price_drop_at` ([Bends.lean](./DeterministicInsertion/Bends.lean)); `path_replacement`, `coverPrice_passage_packets` ([Enlargement.lean](./DeterministicInsertion/Enlargement.lean)); `OfflineTour.empty_stretch_weight` ([Offline.lean](./DeterministicInsertion/Offline.lean)) |
| Corollary 4.18, Lemma 4.19 | `OfflineTour.exceptional_nets` ([Competitive.lean](./DeterministicInsertion/Competitive.lean)); `enlargement` ([Enlargement.lean](./DeterministicInsertion/Enlargement.lean)) |
| Definitions 4.21 and 4.22, Lemma 4.23 | `nodeChart`, `Oriented`, `Good`, `Mistaken`, `nodeChart_matches`, `birth_chart_order` ([Orientation.lean](./DeterministicInsertion/Orientation.lean)); `nodeChart_agrees_up` ([ReadPassage.lean](./DeterministicInsertion/ReadPassage.lean)) |
| Lemma 4.24, Corollary 4.25, Lemmas 4.26 and 4.27 | `good_children_order`, `good_adjacent_pair`, `agree_child_of_agree_parent` ([ExitOrder.lean](./DeterministicInsertion/ExitOrder.lean)); `LevelTree.up_chart_mono` ([LevelTree.lean](./DeterministicInsertion/LevelTree.lean)) |
| The remark after Corollary 4.25 | `ChartOn.parent_mono_of_separated`, `LevelTree.up_chart_mono_of_separated` ([SeparatedParents.lean](./DeterministicInsertion/SeparatedParents.lean)) |
| Proposition 4.29 (order preservation) | `three_paths_order` ([ExitPaths.lean](./DeterministicInsertion/ExitPaths.lean)) |
| Lemmas 4.30, 4.31 and 4.32 | `mistake_scale_small`, `MistakeMark`, `exists_mistakeMark` ([MistakeMarks.lean](./DeterministicInsertion/MistakeMarks.lean)); `BallPassage.matched_step` ([Passages.lean](./DeterministicInsertion/Passages.lean)); `follow_inward` ([ReadPassage.lean](./DeterministicInsertion/ReadPassage.lean)) |
| Theorem 4.33 (mistake budget) | `SelectedMarks.weight_le` ([MistakeBudget.lean](./DeterministicInsertion/MistakeBudget.lean)) |
| Lemmas 4.35, 4.36, 4.37 and 4.38 | `marked_polygon_length` ([Cost.lean](./DeterministicInsertion/Cost.lean)); `neighbor_defect_step`, `anchored_defects_step` ([Account.lean](./DeterministicInsertion/Account.lean)); `Healthy.insert`, `LedgerTrace.total_le`, `LedgerTrace.account_left` ([Ledger.lean](./DeterministicInsertion/Ledger.lean)); `ChartOn.card_near_site` ([Charges.lean](./DeterministicInsertion/Charges.lean)) |
| Lemmas 4.39, 4.40 and 4.41 | `bad_sites_weight` ([BadLevels.lean](./DeterministicInsertion/BadLevels.lean)); `RegularAt.middle_center` ([Finish.lean](./DeterministicInsertion/Finish.lean)); `exists_exitCharge` ([ExitCharges.lean](./DeterministicInsertion/ExitCharges.lean)) |
| Theorem 4.42 | `frame_cycle_competitive` ([Competitive.lean](./DeterministicInsertion/Competitive.lean)); `Runs.competitive` ([Result.lean](./DeterministicInsertion/Result.lean)) |

## Differences in presentation

The paper follows the formal proofs closely, including all constants. It differs
in the following points of presentation.

- **The tour order.** The paper defines the tour order level by level and proves
  Lemma 3.1 with *keys* (Section 3.1); the formalization uses only the keys: the key of a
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
- **Extensions.** Lemmas 4.14 and 4.16 are formalized with a general precision `e`, as
  stated in the paper, and Theorem 6.1 for every closed curve that is 1-Lipschitz and
  passes through the sites (`TourFrame`). In Section 5, the guide is represented by the
  list of its nodes in tour order, the placement of a batch is defined from the current
  guide (`rebuildBatch`), as in Section 5.2, and Lemma 5.2 shows that this never moves a
  request. In Section 6, `β^p` is written as `(β^2)^(p/2)`, the sums are taken in
  `ENNReal`, and the `α`-numbers of Corollary 6.11 are defined with infima and suprema in
  `ENNReal`; the space in Corollaries 6.11 and 6.13 need only be connected.
- **Algorithms on the line.** The claims of Section 3.3 and Remark 3.6 are proved for
  trees with the side rule and any choice of parents (`SideTree`), which covers both the
  algorithm and its modification in Remark 3.6 (`RunsMod`).

- **Lower bounds.** In Section 7, the metric of `M_ρ` is defined by equation (7), with
  all distances doubled so that they are natural numbers (`d2`) and the points of the
  cycle `C_ρ` numbered by their positions `0, 1, …, 2m - 1`; the formalization checks that
  this is a metric with the distances listed in the proof. It averages over all
  permutations `ρ` of `Fin m`, and the bound on the length holds for every tour through
  the input (`tour_bound`). In the array model, an algorithm is turned into an insertion
  algorithm by reading its array from left to right during the first `n` arrivals
  (`arrayTour`). The adversary of Theorem 7.3 decides when an epoch ends by expected
  numbers of large gaps (`endStage`), so the bad input is fixed in advance.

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
| packing near anchors (Lemma 4.19) | `enlargement` |
| constants `C_exc`, `C_src`, `C` | `exceptionalConstant`, `sourceConstant`, `competitiveConstant` |

## License

Copyright 2026 Jakub Tarnawski. Licensed under the Apache License, Version 2.0; see
[LICENSE](./LICENSE).
