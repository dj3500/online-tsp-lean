module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.Topology.MetricSpace.Basic

/-!
# A constant-competitive algorithm for online metric TSP

This file states the theorems of the paper

> Jakub Tarnawski. *A Constant-Competitive Algorithm for Online Metric TSP.*

using only Mathlib and the short definitions below. They are proved in `Solution`.

* `exists_constant_competitive_online_tsp`, the main theorem: there is a deterministic online
  algorithm for online metric TSP with arbitrary insertions that is `C`-competitive in every metric
  space, for an absolute constant `C < 5 * 10 ^ 24`.
* `exists_competitive_online_array`: for every `δ > 0` there is a deterministic online algorithm
  that writes `n` requests irrevocably into an array of `⌊n ^ (1 + δ)⌋` cells so that, after every
  arrival, reading the occupied cells from left to right gives a path at most `C` times as long
  as a shortest path through the requests received so far, for a constant `C` depending only on
  `δ`.
* `david_schul_without_doubling`: the necessary condition of David and Schul for rectifiability,
  which bounds a sum of `β`-numbers by the one-dimensional Hausdorff measure, holds in every
  connected metric space, without their doubling assumption, as they conjectured.
* `randomized_lower_bound` and `no_randomized_competitive_below_two`: no online algorithm for
  online metric TSP with arbitrary insertions, not even a randomized one, is better than
  `2`-competitive.
* `randomized_array_space_lower_bound`: in the array model, not even a randomized algorithm can be
  `c`-competitive with `n ^ (1 + 1 / (32 c + 3))` cells, already on inputs of `n` distinct
  requests in `[0, 1]` when only the final array is compared with the optimum, so the exponent
  `1 + δ` of `exists_competitive_online_array` cannot be replaced by `1 + o(1)`.

## Online metric TSP with arbitrary insertions

In *online metric TSP with arbitrary insertions*, points of a metric space, called *requests*, arrive
one at a time, and an online algorithm maintains a *tour* of all requests received so far, that
is, a cyclic ordering of them. When a request arrives, the algorithm learns its distances to the
earlier requests and inserts it between two consecutive points of the current tour; the relative
order of the earlier requests can never be changed. The algorithm is *`C`-competitive* if, after
every arrival, its tour is at most `C` times as long as a shortest tour through the requests
received so far.

We model an algorithm as a function `A` that maps the list of requests received so far, in order
of arrival, to the current tour, written as a list; the tour returns from the last point of the
list to the first. The same function `A` must work in every metric space (of a given universe).
The theorem `exists_constant_competitive_online_tsp` states that there is such an `A` with the
following four properties, for an absolute constant `C` with `0 < C < 5 * 10 ^ 24`.

1. *Legal insertions.* When a new request `x` arrives, the new tour is obtained from the previous
   tour by inserting `x` at one position.
2. *Every request is visited.* The tour `A xs` is a permutation of the list `xs` of requests,
   including repeated requests.
3. *Only distances are used.* Relabeling the requests by any map that preserves the distances
   between them relabels the tour in the same way. Hence the tour depends only on the order of
   arrival and on the distances between the requests, as for an online algorithm that learns
   only these distances.
4. *Constant competitive ratio.* The tour is at most `C` times as long as every tour through the
   same requests, in particular a shortest one.

The algorithm is deterministic, since `A` is a function. The formal development also proves that
an implementation with exact rational arithmetic computes the same tours with a polynomial number
of bit operations; that statement is not part of this file.

## Online metric TSP in an array

In the *array model* of online metric TSP, the number `n` of requests, called the *horizon*, is
known in advance, and the algorithm stores the requests in an array whose cells are numbered
`0, 1, 2, …`. When a request arrives, the algorithm learns its distances to the earlier requests
and must immediately write it into an empty cell. The write is irrevocable: the request stays in
its cell, and no other request is ever written into that cell. Reading the occupied cells from
left to right gives a path through the requests received so far. The *length* of a path is the
sum of the distances between consecutive points (`linearLength`); unlike a tour, a path does not
return from its last point to its first. The goal is to use few cells while keeping this path
short after every arrival.

We model an algorithm as a function `A` that maps the horizon `n` and the list `xs` of requests
received so far, in order of arrival, to the contents of the array, written as a list of pairs
`(c, x)`, each meaning that cell `c` holds the request `x`. As before, the same function `A` must
work in every metric space. The theorem `exists_competitive_online_array` states that for every
real `δ > 0` there are a constant `C > 0` and such an `A` with the following four properties.
Properties 2 and 4 are required for every horizon `n ≥ 1`, after each of the first `n` arrivals.

1. *One irrevocable write per arrival.* While fewer than `n` requests have arrived, the arrival of
   a new request `x` adds exactly one pair `(c, x)` to the contents of the array, for a cell `c`
   that was empty, and keeps all the other pairs. Formally, the new list of pairs is a
   permutation of the old list with `(c, x)` added.
2. *An array of `⌊n ^ (1 + δ)⌋` cells holding every request once.* The pairs are listed in
   strictly increasing order of their cells. Hence no cell holds two requests, and the requests,
   taken in the order of the list, form the path read from the array. Every occupied cell is
   smaller than `⌊n ^ (1 + δ)⌋`, so only the cells `0, …, ⌊n ^ (1 + δ)⌋ - 1` are used. The
   requests stored in the array are exactly the requests received, including repeated requests.
3. *Only distances are used.* Relabeling the requests by any map that preserves the distances
   between them keeps every request in the same cell and relabels the contents of the array in
   the same way. Hence the cells depend only on the horizon, on the order of arrival, and on the
   distances between the requests, as for an online algorithm that learns only these distances.
4. *Constant competitive ratio.* The path read from the array is at most `C` times as long as
   every path through the same requests, that is, every ordering of them, and in particular a
   shortest one.

The constant `C` and the function `A` depend only on `δ`: they are chosen before the metric
space, the horizon, and the requests. The algorithm is deterministic and online, since `A n xs` is
a function of the horizon and of the requests received so far. The formal development also proves
that, for fixed `δ`, an implementation with exact rational arithmetic computes the same array
contents with a polynomial number of bit operations (`binaryArray` and
`arrayPrefixWork_polynomial`, combined in
`DeterministicInsertion.Extension.polynomial_array_online_tsp`); that statement is not part of
this file.

## The David–Schul estimate without doubling

Let `Y` be a metric space. For three points `x`, `y`, `w` of `Y`, the *triangle defect*
`minDefect x y w` is the sum of the two shorter side lengths of the triangle `x y w` minus the
longest one. It is nonnegative, and it is `0` exactly when the three points can be placed on the
real line with the same mutual distances. For the closed ball `B` of center `z` and radius
`s > 0`, David and Schul define the *`β`-number* `β∞(B) ≥ 0` by

  `β∞(B) ^ 2 = (1 / s) * sup {minDefect x y w | x, y, w ∈ B}`,

formalized as `betaSquared z s`. It lies between `0` and `2`. It is `0` exactly when every three
points of the ball can be placed on the real line with the same mutual distances, and it is small
when every three points of the ball are close to that, relative to the radius.

Let `A ≥ 1` and `p > 2`. For every integer `i`, let `X i` be a set of points of `Y` whose mutual
distances are at least `2 ^ (-i)`, and associate with every `z ∈ X i` the closed ball
`B(z, A * 2 ^ (-i))`. When every `X i` is a maximal such set (a `2 ^ (-i)`-net of `Y`) and the sets
are nested, these balls form a *multiresolution family* in the sense of David and Schul. Here only
the dyadic separation of each `X i` is assumed: no nesting, no covering property, and no doubling
condition on `Y`. The theorem `david_schul_without_doubling` states that there is a constant
`C > 0`, depending only on `A` and `p`, such that for every connected metric space `Y` and all
such sets `X i`,

  `∑ over all i ∈ ℤ and z ∈ X i of β∞(B(z, A * 2 ^ (-i))) ^ p * (A * 2 ^ (-i))  ≤  C * H¹(Y)`,

where `H¹(Y)` is the one-dimensional Hausdorff measure of `Y`. In the formal statement:

* The sum runs over all pairs `(i, z)` with `z ∈ X i`, so every ball is counted once for each of
  its centers and scales, and `β∞(B) ^ p` is written as `betaSquared z s ^ (p / 2)`.
* `H¹(Y)` is `μH[1] univ`, Mathlib's one-dimensional Hausdorff measure of the whole space. Mathlib
  normalizes it so that on the real line it agrees with Lebesgue measure
  (`MeasureTheory.hausdorffMeasure_real`); in particular, an interval has measure equal to its
  length. To speak about measures, `Y` carries its Borel σ-algebra.
* The sum and the right-hand side are taken in `[0, ∞]` (`ENNReal`). So the sum is the supremum
  of its finite partial sums, the sets `X i` may be infinite, and `H¹(Y) = ∞` is allowed, in which
  case the inequality holds trivially.
* Connectedness is stated as `IsPreconnected univ`, which also allows the empty space.

David and Schul proved this estimate under the assumption that the space is doubling (their
Theorem A) and conjectured that this assumption can be removed (their Remark 1.6): G. C. David
and R. Schul, *A sharp necessary condition for rectifiable curves in metric spaces*, Rev. Mat.
Iberoam. 37 (2021).

## Randomized algorithms and the lower bound

A *randomized online algorithm* is a probability distribution over deterministic online
algorithms. We model it by a probability space `Ω` with a probability measure `μ` and, for every
outcome `ω`, a deterministic online algorithm `A ω` as in the main theorem: a function from the
list of requests received so far to the current tour, defined uniformly for all metric spaces,
with the properties 1–3 of the main theorem (legal insertions, every request visited, only
distances used). The input is fixed in advance, without knowledge of the outcome `ω`; this is
the *oblivious adversary* of online algorithms. The cost of the algorithm on an input `xs` is the
expected length `∫ ω, tourLength (A ω xs) ∂μ` of its tour. So that this expectation is defined,
the length of the tour is required to be a measurable function of `ω`, for every input. A
deterministic algorithm is the special case of a probability space with a single point.

The theorem `randomized_lower_bound` states that for every natural number `m ≥ 4` and every
randomized online algorithm there are a metric space, an input `xs` of `2 * m` distinct requests
in it, with all distances between them in `{1/2, 1, 3/2, 2}`, and a shortest tour `t`
through these requests, of length `m`, such that the expected length of the tour of the
algorithm on `xs` is at least `2 - 3 / √m - 4 / m` times the length of `t`. The theorem
`no_randomized_competitive_below_two` deduces that for every `C < 2` no randomized online
algorithm is `C`-competitive: for some input `xs` and some tour `t` through its requests, the
expected length of the tour of the algorithm on `xs` exceeds `C` times the length of `t`.

## Space for randomized algorithms in the array model

The theorem `randomized_array_space_lower_bound` shows that the number of cells in
`exists_competitive_online_array` cannot be reduced to `n ^ (1 + o(1))`, not even by a randomized
algorithm, already for requests on the real line. A randomized online algorithm in the array
model for the horizon `n` is modeled by a probability space `Ω` with a probability measure `μ` and,
for every outcome `ω`, a function `A ω` that maps the list `xs` of real numbers received so far to
the contents of the array, with the properties 1 and 2 of `exists_competitive_online_array` for
this horizon, except that every occupied cell must be smaller than `n ^ (1 + 1 / (32 * c + 3))`.
(Property 3 is not needed for a lower bound.) The contents of the array on a fixed input take
finitely many values; they are required to be a random variable in the sense that, for every
input and all possible contents, the set of outcomes that produce these contents is measurable.
The input is fixed in advance, without knowledge of the outcome `ω`.

The theorem states that for every `c ≥ 1` there is an `n₀` such that for every horizon `n ≥ n₀`
and every such algorithm there are an input `xs` of exactly `n` distinct requests, all in
`[0, 1]`, and an ordering `t` of them such that the expected length of the path read from the
array after all `n` requests have arrived is larger than `c` times the length of `t`. So the
algorithm is not `c`-competitive, even when only the final array, after the whole input, is
compared with the optimum. The formal development also proves a variant in which every prefix of
the input is compared with its own optimum: then the lower bound holds even if the algorithm knows
in advance that the input consists of `n` distinct requests in `[0, 1]` among which are `0` and
`1`, so that the optimum of the whole input is known to be `1`
(`DeterministicInsertion.LowerBound.randomized_array_space_lower_bound_known_optimum`); that
statement is not part of this file.
-/

@[expose] public section

namespace OnlineTSP

universe u v

/-- The length of the path that starts at `a` and then visits the points of `l` in order, that
is, the sum of the distances between consecutive points. -/
noncomputable def pathLength {β : Type u} [PseudoMetricSpace β] (a : β) : List β → ℝ
  | [] => 0
  | b :: l => dist a b + pathLength b l

/-- The length of the closed tour that visits the points of `l` in order and then returns from
the last point to the first. The empty tour has length `0`. -/
noncomputable def tourLength {β : Type u} [PseudoMetricSpace β] : List β → ℝ
  | [] => 0
  | a :: l => pathLength a (l ++ [a])

/-- **Main theorem.** There is a deterministic online algorithm for online metric TSP with arbitrary
insertions that only uses distances between requests and is `C`-competitive in every metric
space, for an absolute constant `C` with `0 < C < 5 * 10 ^ 24`. See the module documentation for
the meaning of the four properties. -/
theorem exists_constant_competitive_online_tsp :
    ∃ C : ℝ, 0 < C ∧ C < 5 * 10 ^ 24 ∧
      ∃ A : ∀ {β : Type u} [MetricSpace β], List β → List β,
        (∀ {β : Type u} [MetricSpace β] (xs : List β) (x : β),
          ∃ l r, A xs = l ++ r ∧ A (xs ++ [x]) = l ++ x :: r) ∧
        (∀ {β : Type u} [MetricSpace β] (xs : List β), (A xs).Perm xs) ∧
        (∀ {β γ : Type u} [MetricSpace β] [MetricSpace γ] (f : β → γ) (xs : List β),
          (∀ a ∈ xs, ∀ b ∈ xs, dist (f a) (f b) = dist a b) → A (xs.map f) = (A xs).map f) ∧
        (∀ {β : Type u} [MetricSpace β] (xs t : List β), t.Perm xs →
          tourLength (A xs) ≤ C * tourLength t) := by
  sorry

/-- The length of the path that visits the points of `l` in order, that is, the sum of the
distances between consecutive points. Unlike `tourLength`, it does not return from the last point
to the first. A list with at most one point has length `0`. -/
noncomputable def linearLength {β : Type u} [PseudoMetricSpace β] : List β → ℝ
  | [] => 0
  | a :: l => pathLength a l

/-- **Online metric TSP in an array.** For every `δ > 0` there are a constant `C > 0` and a
deterministic online algorithm `A`, both depending only on `δ`, that work in every metric space as
follows. Given the horizon `n`, the algorithm writes each of the first `n` requests, when it
arrives, irrevocably into one empty cell of an array with cells `0, …, ⌊n ^ (1 + δ)⌋ - 1`; it uses
only the distances between the requests; and after every arrival, the path obtained by reading
the occupied cells from left to right is at most `C` times as long as every path through the
requests received so far. Here `A n xs` is the list of pairs `(cell, request)` in the array after
the requests `xs` have arrived. See the module documentation for the meaning of the four
properties. -/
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
          t.Perm xs → linearLength ((A n xs).map Prod.snd) ≤ C * linearLength t) := by
  sorry

/-- The *triangle defect* of three points `x`, `y`, `z`, in the sense of David and Schul: the sum
of the two shorter side lengths of the triangle `x y z` minus the longest one. It is written as
the minimum of `d(a, b) + d(b, c) - d(a, c)` over the three rotations `(a, b, c)` of `(x, y, z)`,
that is, over the three choices of the middle point `b`. It is nonnegative, and it is `0` exactly
when one of the three points lies between the other two, in the sense that the triangle
inequality for the longest side is an equality. -/
noncomputable def minDefect {Y : Type u} [MetricSpace Y] (x y z : Y) : ℝ :=
  min (dist x y + dist y z - dist x z)
    (min (dist y z + dist z x - dist y x) (dist z x + dist x y - dist z y))

/-- The square `β∞(B) ^ 2` of the `β`-number of David and Schul of the closed ball `B` with
center `z` and radius `s`: the supremum of `minDefect x y w` over all points `x`, `y`, `w` of `B`,
divided by `s`. By the triangle inequality every such defect is at most `2 * s`, so for `s > 0`
this is the least upper bound of a nonempty bounded set of reals, and `betaSquared z s` lies
between `0` and `2`. -/
noncomputable def betaSquared {Y : Type u} [MetricSpace Y] (z : Y) (s : ℝ) : ℝ :=
  sSup {d | ∃ x ∈ Metric.closedBall z s, ∃ y ∈ Metric.closedBall z s,
    ∃ w ∈ Metric.closedBall z s, d = minDefect x y w} / s

open scoped MeasureTheory in
/-- **The David–Schul estimate without doubling**, conjectured by David and Schul. For all reals
`A ≥ 1` and `p > 2` there is a constant `C > 0`, depending only on `A` and `p`, with the following
property. Let `Y` be a connected metric space, with no doubling condition, and for every integer
`i` let `X i` be a set of points of `Y` such that distinct points of `X i` are at distance at
least `2 ^ (-i)`. Then the sum, over all integers `i` and all `z ∈ X i`, of
`β∞(B(z, A * 2 ^ (-i))) ^ p * (A * 2 ^ (-i))` is at most `C` times the one-dimensional Hausdorff
measure of `Y`. The sum and the measure are taken in `[0, ∞]`. See the module documentation for
the definitions and conventions. -/
theorem david_schul_without_doubling {A p : ℝ} (hA : 1 ≤ A) (hp : 2 < p) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Y : Type u} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y],
        IsPreconnected (Set.univ : Set Y) →
        ∀ X : ℤ → Set Y, (∀ i, (X i).Pairwise fun z w => (2 : ℝ) ^ (-i) ≤ dist z w) →
          (∑' q : {q : ℤ × Y // q.2 ∈ X q.1},
            ENNReal.ofReal (betaSquared q.1.2 (A * (2 : ℝ) ^ (-q.1.1)) ^ (p / 2) *
              (A * (2 : ℝ) ^ (-q.1.1)))) ≤
            ENNReal.ofReal C * μH[1] (Set.univ : Set Y) := by
  sorry

open MeasureTheory in
/-- **A lower bound for randomized algorithms.** Let `m ≥ 4`, and let `A` be a randomized online
algorithm: for every outcome `ω` of the probability space `(Ω, μ)`, `A ω` is a deterministic
online algorithm with the properties 1–3 of `exists_constant_competitive_online_tsp`, and the
length of its tour on every input is a measurable function of `ω`. Then there are a metric space,
an input `xs` of `2 * m` distinct requests in it, with all distances between them in
`{1/2, 1, 3/2, 2}`, and a shortest tour `t` through these requests, of length `m`, such that the
expected length of the tour of `A` on `xs` is at least `2 - 3 / √m - 4 / m` times the length of
`t`. See the module documentation. -/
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
      (2 - 3 / Real.sqrt m - 4 / m) * tourLength t ≤ ∫ ω, tourLength (A ω xs) ∂μ := by
  sorry

open MeasureTheory in
/-- **No randomized algorithm is better than `2`-competitive.** For every `C < 2` and every
randomized online algorithm `A` as in `randomized_lower_bound`, there are a metric space, an
input `xs` in it, and a tour `t` through the requests of `xs` such that the expected length of
the tour of `A` on `xs` is larger than `C` times the length of `t`. So `A` is not
`C`-competitive, even against an adversary who fixes the input in advance. -/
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
      C * tourLength t < ∫ ω, tourLength (A ω xs) ∂μ := by
  sorry

open MeasureTheory in
/-- **Space for randomized algorithms in the array model.** For every `c ≥ 1` there is an `n₀`
such that for every horizon `n ≥ n₀` the following holds. Let `A` be a randomized online algorithm
in the array model for `n` requests on the real line: for every outcome `ω` of the probability
space `(Ω, μ)`, `A ω xs` is the list of pairs `(cell, request)` in the array after the requests
`xs` have arrived; each arrival is written into one empty cell; the pairs are listed in
increasing order of their cells, which are smaller than `n ^ (1 + 1 / (32 c + 3))`; the requests
in the array are those received; and the contents of the array on every input are a random
variable. Then there are an input `xs` of exactly `n` distinct requests in `[0, 1]` and an
ordering `t` of them such that the expected length of the path read from the array after all the
requests of `xs` have arrived is larger than `c` times the length of `t`. See the module
documentation. -/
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
          c * linearLength t < ∫ ω, linearLength ((A ω xs).map Prod.snd) ∂μ := by
  sorry

end OnlineTSP
