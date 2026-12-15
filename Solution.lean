module

public import Mathlib.Topology.MetricSpace.Basic
public import DeterministicInsertion

/-!
# Proof of the main theorem

This file proves `OnlineTSP.exists_constant_competitive_online_tsp`, stated in `Challenge`, from the
formal development in `DeterministicInsertion`. The definitions `pathLength` and `tourLength` are
repeated verbatim from `Challenge`. The algorithm is `DeterministicInsertion.onlineTour`; its
properties are `onlineTour_legal`, `onlineTour_perm`, `onlineTour_map`, and
`onlineTour_competitive`, and the constant is `competitiveConstant`.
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

theorem pathLength_eq_pathFrom {β : Type u} [MetricSpace β] (a : β) (l : List β) :
    pathLength a l = DeterministicInsertion.pathFrom a l := by
  induction l generalizing a with
  | nil => simp [pathLength, DeterministicInsertion.pathFrom]
  | cons b l ih => simp [pathLength, DeterministicInsertion.pathFrom, ih]

theorem tourLength_eq_listCycleLength {β : Type u} [MetricSpace β] (l : List β) :
    tourLength l = DeterministicInsertion.listCycleLength l := by
  cases l with
  | nil => simp [tourLength, DeterministicInsertion.listCycleLength]
  | cons a l => simp [tourLength, DeterministicInsertion.listCycleLength, pathLength_eq_pathFrom]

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
  refine ⟨DeterministicInsertion.competitiveConstant, DeterministicInsertion.competitiveConstant_pos,
    ?_, fun {β} _ xs => @DeterministicInsertion.onlineTour β _ (Classical.decEq β) xs,
    ?_, ?_, ?_, ?_⟩
  · norm_num [DeterministicInsertion.competitiveConstant, DeterministicInsertion.sourceConstant,
      DeterministicInsertion.exceptionalConstant, DeterministicInsertion.ε]
  · intro β _ xs x
    exact @DeterministicInsertion.onlineTour_legal β _ (Classical.decEq β) xs x
  · intro β _ xs
    exact @DeterministicInsertion.onlineTour_perm β _ (Classical.decEq β) xs
  · intro β γ _ _ f xs hf
    exact @DeterministicInsertion.onlineTour_map β γ _ _ (Classical.decEq β) (Classical.decEq γ)
      f xs hf
  · intro β _ xs t ht
    rw [tourLength_eq_listCycleLength, tourLength_eq_listCycleLength]
    exact @DeterministicInsertion.onlineTour_competitive β _ (Classical.decEq β) xs t ht

end OnlineTSP
