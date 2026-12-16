# A Constant-Competitive Algorithm for Online TSP: Lean formalization

This repository contains a Lean 4 formalization of the main theorem of the manuscript

> Jakub Tarnawski. *A Constant-Competitive Algorithm for Online TSP.*

In *online TSP with arbitrary insertions*, which the paper simply calls *online
TSP*, points of a metric space arrive one at a time. An algorithm maintains a tour
of all points received so far: each new point is inserted between two consecutive
points of the current tour, and the relative order of the earlier points never
changes. The paper gives the first constant-competitive algorithm for this problem.
It is deterministic, runs in polynomial time, and keeps its tour within a constant
factor of the length of a shortest tour after every arrival, in every metric space.

The formalization covers the algorithm, the complete proof of the competitive
bound with the same constants as in the paper, repeated requests, and a polynomial
bound on the number of bit operations of an exact-arithmetic implementation. The
paper follows the formal proof closely; its Appendix A describes the formalization.
Section, lemma, and theorem numbers below refer to the current version of the paper.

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
the main result in the namespace `OnlineTSP` (see below). The development consists of
about 8,300 lines in 42 files. Apart from the deliberate placeholder in
[Challenge.lean](./Challenge.lean), it contains no `sorry`; it declares no axioms and
does not use `native_decide`. To list the axioms that the main theorem depends on,
compile a file containing

```lean
import DeterministicInsertion
#print axioms DeterministicInsertion.deterministic_online_metric_tsp
```

with `lake env lean <file>`. The output lists only the standard axioms `propext`,
`Classical.choice`, and `Quot.sound`.

## Statement for auditing

[Challenge.lean](./Challenge.lean) states the main result using only Mathlib, in a
form that is short enough to audit:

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

[Solution.lean](./Solution.lean) proves this statement from the development, with the
same definitions of `pathLength` and `tourLength`. The algorithm is `onlineTour`, and
property 3 is `onlineTour_map` in
[Equivariance.lean](./DeterministicInsertion/Equivariance.lean). The file
[comparator.json](./comparator.json) configures Lean's comparator, which checks that
`Solution` proves exactly the statement in `Challenge`, using only the axioms
`propext`, `Classical.choice`, and `Quot.sound`:

```sh
lake comparator --config comparator.json
```

The comparator builds the project in a `bwrap` sandbox (see `lake comparator --help`).
The file [formalization.yaml](./formalization.yaml) records metadata about the project,
such as its sources, licence, classification, and the use of AI, in the
[formalization.yaml](https://github.com/mathlib-initiative/formalization.yaml) format.

## Combined statement with the implementation

The statement above does not include the running time. The combined statement, with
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

## Correspondence with the paper

The following table is Table 2 of the paper.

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
| Lemmas 6.4, 6.5, 6.6 and 6.7 | `bend_weight` (Bends.lean); `coverPrice_passage_packets` (Enlargement.lean); `chart_failure_weight` (ChartFailures.lean); `OfflineTour.empty_stretch_weight` (Offline.lean) |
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

The paper follows the formal proof closely, including all constants. It differs
in three points of presentation.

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
