module

public import DeterministicInsertion.Passages

/-!
# Credit at a marked occurrence

Represent a cyclic list with one distinguished occurrence of `p` by its tail, starting
immediately after that occurrence. The two sides use the first label different from `p`
when reading the tail forward and backward.
-/

@[expose] public section

open scoped BigOperators

namespace DeterministicInsertion

variable {α : Type*} [PseudoMetricSpace α] [DecidableEq α]

def firstOther (p : α) (l : List α) : Option α := l.find? fun x => x ≠ p

def rightNeighbor (p : α) (l : List α) : α := (firstOther p l).getD p

def leftNeighbor (p : α) (l : List α) : α := rightNeighbor p l.reverse

def splitCredit (p x : α) (l r : List α) : ℝ :=
  let a := l.reverse.headD p
  let b := r.headD p
  if p = x ∨ p = a ∨ p = b then defect a x b else 0

theorem splitCredit_nonneg (p x : α) (l r : List α) : 0 ≤ splitCredit p x l r := by
  dsimp only [splitCredit]
  split
  · exact defect_nonneg _ _ _
  · exact le_rfl

theorem splitCredit_reverse (p x : α) (l r : List α) :
    splitCredit p x r.reverse l.reverse = splitCredit p x l r := by
  simp only [splitCredit, List.reverse_reverse]
  by_cases h : p = x ∨ p = l.reverse.headD p ∨ p = r.headD p
  · have h' : p = x ∨ p = r.headD p ∨ p = l.reverse.headD p := by tauto
    simp only [h, h', ite_true]
    exact defect_reverse _ _ _
  · have h' : ¬ (p = x ∨ p = r.headD p ∨ p = l.reverse.headD p) := by tauto
    simp only [h, h', ite_false]

omit [PseudoMetricSpace α] in
private theorem headD_eq_of_no_other {p : α} {l : List α} (h : firstOther p l = none) :
    l.reverse.headD p = p := by
  cases hr : l.reverse with
  | nil => rfl
  | cons b t =>
    have hb : b ∈ l := List.mem_reverse.mp (by rw [hr]; simp)
    have he := List.find?_eq_none.mp h b hb
    change ¬ decide (b ≠ p) = true at he
    simpa using he

omit [PseudoMetricSpace α] in
private theorem firstOther_append (p : α) (l r : List α) :
    firstOther p (l ++ r) = (firstOther p l).or (firstOther p r) :=
  List.find?_append

private theorem rightNeighbor_step (p x : α) (l r : List α) :
    let c := splitCredit p x l r
    let before := l ++ r
    let after := l ++ x :: r
    rightNeighbor p after = rightNeighbor p before ∨
      c = 2 * dist p (rightNeighbor p after) ∨
      (leftNeighbor p after = leftNeighbor p before ∧
        c = defect p (rightNeighbor p after) (rightNeighbor p before)) := by
  dsimp only
  cases hl : firstOther p l with
  | some a =>
    exact Or.inl (by simp only [rightNeighbor, firstOther_append, hl, Option.some_or])
  | none =>
    by_cases hx : x = p
    · left
      subst x
      simp [rightNeighbor, firstOther, List.find?_append]
    · have hnew : rightNeighbor p (l ++ x :: r) = x := by
        simp only [rightNeighbor, firstOther_append, hl, Option.none_or]
        simp [firstOther, hx]
      have hcredit : splitCredit p x l r = defect p x (r.headD p) := by
        dsimp only [splitCredit]
        rw [headD_eq_of_no_other hl]
        simp
      rw [hnew, hcredit]
      by_cases hr : r.headD p = p
      · right; left
        rw [hr]
        simp [defect, dist_comm x p, two_mul]
      · right; right
        cases r with
        | nil => exact (hr rfl).elim
        | cons b r =>
          change b ≠ p at hr
          have h₀ : rightNeighbor p (l ++ b :: r) = b := by
            simp only [rightNeighbor, firstOther_append, hl, Option.none_or]
            simp [firstOther, hr]
          have h₁ : ∃ a, firstOther p (b :: r).reverse = some a := by
            cases h : firstOther p (b :: r).reverse with
            | some a => exact ⟨a, rfl⟩
            | none =>
              have hb := List.find?_eq_none.mp h b (by simp)
              exact (hb (by simp [hr])).elim
          obtain ⟨a, ha⟩ := h₁
          have he : leftNeighbor p (l ++ x :: b :: r) = leftNeighbor p (l ++ b :: r) := by
            simp only [leftNeighbor, rightNeighbor, List.reverse_append,
              List.reverse_cons (a := x), List.append_assoc, firstOther_append, ha, Option.some_or]
          exact ⟨he, by rw [h₀]; rfl⟩

private theorem leftNeighbor_step (p x : α) (l r : List α) :
    let c := splitCredit p x l r
    let before := l ++ r
    let after := l ++ x :: r
    leftNeighbor p after = leftNeighbor p before ∨
      c = 2 * dist p (leftNeighbor p after) ∨
      (rightNeighbor p after = rightNeighbor p before ∧
        c = defect p (leftNeighbor p after) (leftNeighbor p before)) := by
  have h := rightNeighbor_step p x r.reverse l.reverse
  dsimp only at h ⊢
  simpa only [leftNeighbor, List.reverse_append, List.reverse_cons, List.append_assoc,
    List.singleton_append, List.reverse_reverse, splitCredit_reverse] using h

omit [DecidableEq α] in
private theorem defect_update (a p v x : α) :
    defect a p x ≤ defect a p v + defect p x v := by
  unfold defect
  linarith [dist_triangle a x v]

omit [DecidableEq α] in
private theorem defect_le_twice (a p x : α) : defect a p x ≤ 2 * dist p x := by
  unfold defect
  have h := dist_triangle a x p
  rw [dist_comm x p] at h
  linarith

theorem neighbor_defect_step (p x : α) (l r : List α) :
    let before := l ++ r
    let after := l ++ x :: r
    defect (leftNeighbor p after) p (rightNeighbor p after) ≤
      defect (leftNeighbor p before) p (rightNeighbor p before) + splitCredit p x l r := by
  dsimp only
  rcases rightNeighbor_step p x l r with hr | hr | ⟨hl, hr⟩
  · rcases leftNeighbor_step p x l r with hl | hl | ⟨_, hl⟩
    · rw [hl, hr]
      linarith [splitCredit_nonneg p x l r]
    · rw [hl, defect_reverse (rightNeighbor p (l ++ x :: r)) p (leftNeighbor p (l ++ x :: r))]
      linarith [defect_le_twice (rightNeighbor p (l ++ x :: r)) p (leftNeighbor p (l ++ x :: r)),
        defect_nonneg (leftNeighbor p (l ++ r)) p (rightNeighbor p (l ++ r))]
    · rw [hr, hl, defect_reverse (rightNeighbor p (l ++ r)) p (leftNeighbor p (l ++ x :: r)),
        defect_reverse (rightNeighbor p (l ++ r)) p (leftNeighbor p (l ++ r))]
      exact defect_update _ _ _ _
  · rw [hr]
    linarith [defect_le_twice (leftNeighbor p (l ++ x :: r)) p (rightNeighbor p (l ++ x :: r)),
      defect_nonneg (leftNeighbor p (l ++ r)) p (rightNeighbor p (l ++ r))]
  · rw [hl, hr]
    exact defect_update _ _ _ _

theorem anchored_defects_step (a p x : α) (l r : List α) :
    let before := l ++ r
    let after := l ++ x :: r
    defect a (leftNeighbor p after) p ≤ defect a (leftNeighbor p before) p + splitCredit p x l r ∧
      defect a p (rightNeighbor p after) ≤ defect a p (rightNeighbor p before) + splitCredit p x l r := by
  dsimp only
  constructor
  · rcases leftNeighbor_step p x l r with hl | hl | ⟨_, hl⟩
    · rw [hl]
      linarith [splitCredit_nonneg p x l r]
    · rw [hl]
      have ht := dist_triangle a p (leftNeighbor p (l ++ x :: r))
      have hnon := defect_nonneg a (leftNeighbor p (l ++ r)) p
      unfold defect at hnon ⊢
      rw [dist_comm (leftNeighbor p (l ++ x :: r)) p]
      linarith
    · rw [hl]
      have ht := dist_triangle a (leftNeighbor p (l ++ r)) (leftNeighbor p (l ++ x :: r))
      rw [dist_comm (leftNeighbor p (l ++ r)) (leftNeighbor p (l ++ x :: r))] at ht
      unfold defect
      linarith [dist_comm p (leftNeighbor p (l ++ x :: r)),
        dist_comm p (leftNeighbor p (l ++ r))]
  · rcases rightNeighbor_step p x l r with hr | hr | ⟨_, hr⟩
    · rw [hr]
      linarith [splitCredit_nonneg p x l r]
    · rw [hr]
      linarith [defect_le_twice a p (rightNeighbor p (l ++ x :: r)),
        defect_nonneg a p (rightNeighbor p (l ++ r))]
    · rw [hr]
      exact defect_update _ _ _ _

inductive InsertAround (p : α) (start : List α) : List α → ℝ → Prop
  | refl : InsertAround p start start 0
  | insert {l r : List α} {c : ℝ} (x : α) :
    InsertAround p start (l ++ r) c → InsertAround p start (l ++ x :: r) (c + splitCredit p x l r)

theorem InsertAround.defect_budget {p : α} {start t : List α} {c : ℝ}
    (h : InsertAround p start t c) :
    defect (leftNeighbor p t) p (rightNeighbor p t) ≤
      defect (leftNeighbor p start) p (rightNeighbor p start) + c := by
  induction h with
  | refl => simp
  | @insert l r c x _ ih => linarith [neighbor_defect_step p x l r]

theorem InsertAround.anchored_budget {p : α} {start t : List α} {c : ℝ}
    (h : InsertAround p start t c) (a : α) :
    defect a (leftNeighbor p t) p ≤ defect a (leftNeighbor p start) p + c ∧
      defect a p (rightNeighbor p t) ≤ defect a p (rightNeighbor p start) + c := by
  induction h with
  | refl => simp
  | @insert l r c x _ ih =>
    have hs := anchored_defects_step a p x l r
    exact ⟨by linarith [ih.1, hs.1], by linarith [ih.2, hs.2]⟩

theorem account_at_letter {p : α} {start t : List α} {c₀ c : ℝ}
    (h : InsertAround p start t c)
    (h₀ : defect (leftNeighbor p start) p (rightNeighbor p start) ≤ c₀)
    (hc : 0 ≤ c₀) :
    let a := leftNeighbor p start
    defect a (leftNeighbor p t) p ≤ c₀ + c ∧ defect a p (rightNeighbor p t) ≤ c₀ + c := by
  have h' := h.anchored_budget (leftNeighbor p start)
  have hleft := h'.1
  have hz : defect (leftNeighbor p start) (leftNeighbor p start) p = 0 := by simp [defect]
  rw [hz, zero_add] at hleft
  exact ⟨by linarith, by linarith [h'.2]⟩

theorem mistake_budget {L W M V A : ℝ}
    (hL : 0 ≤ L) (hm : M ≤ 8 * ε * W) (hv : V ≤ L + 2 * M) (ha : A ≤ 3 * V)
    (hw : W ≤ 4800 * M + (3 / 2) * A) : W ≤ 5 * L := by
  have hW : W ≤ (9 / 2) * L + 4809 * (8 * ε) * W := by linarith
  unfold ε at hW
  linarith

end DeterministicInsertion
