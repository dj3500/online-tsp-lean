module

public import Mathlib.Topology.MetricSpace.Basic

/-!
# A constant-competitive algorithm for online TSP

This file states the main theorem of the paper

> Jakub Tarnawski. *A Constant-Competitive Algorithm for Online TSP.*

In *online TSP with arbitrary insertions*, points of a metric space, called *requests*, arrive
one at a time, and an online algorithm maintains a *tour* of all requests received so far, that
is, a cyclic ordering of them. When a request arrives, the algorithm learns its distances to the
earlier requests and inserts it between two consecutive points of the current tour; the relative
order of the earlier requests can never be changed. The algorithm is *`C`-competitive* if, after
every arrival, its tour is at most `C` times as long as a shortest tour through the requests
received so far.

We model an algorithm as a function `A` that maps the list of requests received so far, in order
of arrival, to the current tour, written as a list; the tour returns from the last point of the
list to the first. The same function `A` must work in every metric space (of a given universe).
The theorem states that there is such an `A` with the following four properties, for an absolute
constant `C` with `0 < C < 5 * 10 ^ 24`.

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
-/

@[expose] public section

namespace OnlineTSP

universe u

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

/-- **Main theorem.** There is a deterministic online algorithm for online TSP with arbitrary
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

end OnlineTSP
