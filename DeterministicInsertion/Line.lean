module

public import DeterministicInsertion.Line.Order
public import DeterministicInsertion.Line.Modified
public import DeterministicInsertion.Line.Tours

/-!
# The algorithm on the real line

Section `sec:side-intuition` and Remark `rem:line` of the paper explain the algorithm on
requests in the real line `ℝ`.

* `Line/Order.lean`: the claims of Section `sec:side-intuition` and Remark `rem:line` for the
  tree of the algorithm on the line (`SideTree V ℝ`): correct sides propagate from a node to its
  children, blocks do not cross (by the priority rule, or by separation alone), no node has two
  children born at the same level on the same side, and if the children of the root lie on the
  correct side, then every order `≺_k` is sorted along the line.
* `Line/Modified.lean`: the modified algorithm of Remark `rem:line`, which chooses the sides of
  the children of the root by comparing with the second request, and its invariants.
* `Line/Tours.lean`: the tours. The algorithm sorts the line if the first request is the
  leftmost point (increasing order) or the rightmost point (decreasing order); the modified
  algorithm always sorts the line (in the direction from the first to the second request). In
  all these cases the tour is optimal.
-/
