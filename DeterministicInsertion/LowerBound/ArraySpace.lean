module

public import DeterministicInsertion.LowerBound.ArraySpace.Gaps
public import DeterministicInsertion.LowerBound.ArraySpace.Algorithms
public import DeterministicInsertion.LowerBound.ArraySpace.Input
public import DeterministicInsertion.LowerBound.ArraySpace.Epoch
public import DeterministicInsertion.LowerBound.ArraySpace.Result

/-!
# A space lower bound for randomized algorithms in the array model

For every `c ≥ 1` and every large enough horizon `n`, no randomized online algorithm for online
metric TSP in the array model, already on the real line, is `c`-competitive in expectation if it
only uses the cells below `n ^ (1 + 1 / (32 c + 3))`
(`DeterministicInsertion.LowerBound.randomized_array_space_lower_bound`). The bad input has at
most `n - 2` requests, all in `[0, 1]`, and it is fixed in advance: it depends on the law of the
algorithm, but not on its random choices. The proof adapts the deterministic lower-bound
construction of Azar, Panigrahi and Vardi (ICALP 2026): the decisions of the adversary are based
on *expected* numbers of gaps of the array, which depend only on the law of the algorithm.

* `ArraySpace/Gaps.lean`: lengths of paths, sums over the gaps (pairs of consecutive entries) of
  a list, and the comparison of the gaps of a list with those of a sublist.
* `ArraySpace/Algorithms.lean`: deterministic and randomized online algorithms in the array model,
  large gaps use many cells, and expectations of functions of the array.
* `ArraySpace/Input.lean`: the input of the adversary, made of epochs at the scales
  `4 ^ (i - n - 1)`, each presenting finer and finer grids in stages, and ending when the expected
  number of large current-current gaps is large.
* `ArraySpace/Epoch.lean`: the analysis of one epoch: it ends after at most `k` stages, and it
  adds at least `1 / 8` expected large gap per request.
* `ArraySpace/Result.lean`: the epochs together, the choice of the parameters, and the theorem.
-/

@[expose] public section
