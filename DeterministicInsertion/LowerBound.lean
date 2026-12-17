module

public import DeterministicInsertion.LowerBound.Cycle
public import DeterministicInsertion.LowerBound.Space
public import DeterministicInsertion.LowerBound.Arcs
public import DeterministicInsertion.LowerBound.Result
public import DeterministicInsertion.LowerBound.ArraySpace
public import DeterministicInsertion.LowerBound.FivePoint
public import DeterministicInsertion.LowerBound.ArrayModel
public import DeterministicInsertion.LowerBound.ArrayModelBound

/-!
# Lower bounds for randomized online algorithms

No online algorithm for online metric TSP with arbitrary insertions, not even a randomized one
against an oblivious adversary, is `C`-competitive for any `C < 2`
(`DeterministicInsertion.LowerBound.no_randomized_competitive_below_two`). The quantitative
statement is `DeterministicInsertion.LowerBound.randomized_lower_bound` (Theorem `thm:lower` of
the paper), and the deterministic special case is
`DeterministicInsertion.LowerBound.no_deterministic_competitive_below_two`. In the array model,
randomized algorithms with `n ^ (1 + 1 / (32 c + 3))` cells are not `c`-competitive
(`DeterministicInsertion.LowerBound.randomized_array_space_lower_bound`, Theorem `thm:space-lower`
of the paper).

* `LowerBound/Cycle.lean`: cyclic distances, and counting the Hamiltonian cycles in which two
  given vertices are close.
* `LowerBound/Space.lean`: the metric space of the vertices and the edge midpoints of a
  Hamiltonian cycle, the input, and the optimal tour.
* `LowerBound/Arcs.lean`: every tour through the input is long unless many of its arcs join
  vertices that are close on the cycle.
* `LowerBound/Result.lean`: online algorithms cannot see the cycle while the vertices arrive, and
  averaging over the cycles and over the random choices of the algorithm.
* `LowerBound/FivePoint.lean`: the five-point proof that no deterministic online algorithm is
  better than `5/4`-competitive (Proposition `prop:lower-det` of the paper).
* `LowerBound/ArrayModel.lean` and `LowerBound/ArrayModelBound.lean`: algorithms in the array
  model are insertion algorithms, and the lower bound of `2` holds for them, with the cost of the
  tour or of the path read from the array.
* `LowerBound/ArraySpace.lean`: the space lower bound for randomized algorithms in the array
  model.
-/
