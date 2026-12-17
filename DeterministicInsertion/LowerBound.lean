module

public import DeterministicInsertion.LowerBound.Cycle
public import DeterministicInsertion.LowerBound.Space
public import DeterministicInsertion.LowerBound.Arcs
public import DeterministicInsertion.LowerBound.Result

/-!
# A lower bound of `2` for randomized online algorithms

No online algorithm for online metric TSP with arbitrary insertions, not even a randomized one
against an oblivious adversary, is `C`-competitive for any `C < 2`
(`DeterministicInsertion.LowerBound.no_randomized_competitive_below_two`). The quantitative
statement is `DeterministicInsertion.LowerBound.randomized_lower_bound` (Theorem 13.2 of the
paper), and the deterministic special case is
`DeterministicInsertion.LowerBound.no_deterministic_competitive_below_two`.

* `LowerBound/Cycle.lean`: cyclic distances, and counting the Hamiltonian cycles in which two
  given vertices are close.
* `LowerBound/Space.lean`: the metric space of the vertices and the edge midpoints of a
  Hamiltonian cycle, the input, and the optimal tour.
* `LowerBound/Arcs.lean`: every tour through the input is long unless many of its arcs join
  vertices that are close on the cycle.
* `LowerBound/Result.lean`: online algorithms cannot see the cycle while the vertices arrive, and
  averaging over the cycles and over the random choices of the algorithm.
-/
