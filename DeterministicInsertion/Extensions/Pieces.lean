module

public import DeterministicInsertion.Repeats

/-! Path costs with endpoint changes, for rearrangements of occupied subarrays. -/

@[expose] public section

open scoped BigOperators

namespace DeterministicInsertion.Extension

variable {Y : Type*} [PseudoMetricSpace Y]

noncomputable def linearLength : List Y → ℝ
  | [] => 0
  | a :: l => pathFrom a l

theorem linearLength_nonneg (l : List Y) : 0 ≤ linearLength l := by
  cases l with
  | nil => exact le_rfl
  | cons a l => exact pathFrom_nonneg a l

theorem pathFrom_append_last (a : Y) (l r : List Y) :
    pathFrom a (l ++ r) = pathFrom a l + pathFrom (l.getLastD a) r := by
  induction l generalizing a with
  | nil => simp [pathFrom]
  | cons y l ih => simp only [List.cons_append, pathFrom, List.getLastD_cons, ih, add_assoc]

theorem linearLength_le_cycle (l : List Y) : linearLength l ≤ listCycleLength l := by
  cases l with
  | nil => exact le_rfl
  | cons a l =>
    change pathFrom a l ≤ pathFrom a (l ++ [a])
    rw [pathFrom_append_last]
    exact le_add_of_nonneg_right (pathFrom_nonneg _ _)

theorem linearLength_map_isometricOn {Z : Type*} [PseudoMetricSpace Z] (f : Y → Z) (l : List Y)
    (h : ∀ a ∈ l, ∀ b ∈ l, dist (f a) (f b) = dist a b) :
    linearLength (l.map f) = linearLength l := by
  cases l with
  | nil => rfl
  | cons a r => exact pathFrom_map_isometricOn f a r h

theorem cycle_le_twice_linearLength (l : List Y) : listCycleLength l ≤ 2 * linearLength l := by
  cases l with
  | nil => simp [listCycleLength, linearLength]
  | cons a l =>
    have h : dist a (l.getLastD a) ≤ pathFrom a l := by
      induction l generalizing a with
      | nil => simp [pathFrom]
      | cons x l ih =>
        simp only [List.getLastD_cons, pathFrom]
        exact (dist_triangle a x _).trans (add_le_add (le_refl _) (ih x))
    change pathFrom a (l ++ [a]) ≤ 2 * pathFrom a l
    rw [pathFrom_append_last, pathFrom, pathFrom, add_zero, dist_comm (l.getLastD a)]
    linarith

theorem linearLength_sublist {l r : List Y} (h : l.Sublist r) : linearLength l ≤ linearLength r := by
  have h₀ (a b : Y) (l : List Y) : pathFrom a l ≤ dist a b + pathFrom b l := by
    cases l with
    | nil => simp [pathFrom, dist_nonneg]
    | cons x l => simp only [pathFrom]; linarith [dist_triangle a b x]
  have hp (a : Y) {l r : List Y} (h : l.Sublist r) : pathFrom a l ≤ pathFrom a r := by
    induction h generalizing a with
    | slnil => exact le_rfl
    | cons b h ih => exact (h₀ a b _).trans (add_le_add (le_refl _) (ih b))
    | cons_cons b h ih => exact add_le_add (le_refl _) (ih b)
  induction h with
  | slnil => exact le_rfl
  | @cons l r x h ih =>
    refine ih.trans ?_
    cases r with
    | nil => exact linearLength_nonneg _
    | cons y r =>
      change pathFrom y r ≤ dist x y + pathFrom y r
      linarith [dist_nonneg (x := x) (y := y)]
  | cons_cons x h ih => exact hp x h

structure Piece (Y : Type*) where
  first : Y
  tail : List Y

namespace Piece

def word (l : Piece Y) : List Y := l.first :: l.tail

def last (l : Piece Y) : Y := l.tail.getLastD l.first

noncomputable def length (l : Piece Y) : ℝ := pathFrom l.first l.tail

def append (l r : Piece Y) : Piece Y := ⟨l.first, l.tail ++ r.word⟩

def join (a : Piece Y) (l : List (Piece Y)) : Piece Y :=
  ⟨a.first, a.tail ++ l.flatMap word⟩

omit [PseudoMetricSpace Y] in
@[simp] theorem word_append (a b : Piece Y) : (a.append b).word = a.word ++ b.word := rfl

omit [PseudoMetricSpace Y] in
@[simp] theorem word_join (a : Piece Y) (l : List (Piece Y)) : (a.join l).word = (a :: l).flatMap word := rfl

omit [PseudoMetricSpace Y] in
@[simp] theorem first_append (a b : Piece Y) : (a.append b).first = a.first := rfl

omit [PseudoMetricSpace Y] in
@[simp] theorem last_append (a b : Piece Y) : (a.append b).last = b.last := by
  unfold last
  change (a.tail ++ b.first :: b.tail).getLastD a.first = _
  have h (l : List Y) (w : Y) : (l ++ b.first :: b.tail).getLastD w = b.tail.getLastD b.first := by
    induction l generalizing w with
    | nil => exact List.getLastD_cons
    | cons x l ih => rw [List.cons_append, List.getLastD_cons, ih]
  exact h _ _

omit [PseudoMetricSpace Y] in
theorem first_mem (a : Piece Y) : a.first ∈ a.word := List.mem_cons_self

omit [PseudoMetricSpace Y] in
theorem last_mem (a : Piece Y) : a.last ∈ a.word := List.getLastD_mem_cons

theorem length_append (a b : Piece Y) :
    (a.append b).length = a.length + dist a.last b.first + b.length := by
  unfold length append last word
  rw [pathFrom_append_last, pathFrom, add_assoc]

noncomputable def Δ (a b : Piece Y) : ℝ :=
  dist a.first b.first + b.length - a.length + dist a.last b.last

theorem delta_refl (a : Piece Y) : Δ a a = 0 := by simp [Δ]

theorem delta_trans (a b c : Piece Y) : Δ a c ≤ Δ a b + Δ b c := by
  unfold Δ
  linarith [dist_triangle a.first b.first c.first, dist_triangle a.last b.last c.last]

theorem delta_append (a b a' b' : Piece Y) :
    Δ (a.append b) (a'.append b') ≤ Δ a a' + Δ b b' := by
  simp only [Δ, first_append, last_append, length_append]
  have h := dist_triangle4 a'.last a.last b.first b'.first
  rw [dist_comm a'.last a.last] at h
  linarith

omit [PseudoMetricSpace Y] in
private theorem join_cons (a b : Piece Y) (l : List (Piece Y)) :
    a.join (b :: l) = a.append (b.join l) := by
  cases a; cases b
  simp only [join, append, word, List.flatMap_cons, List.cons_append]

theorem delta_join (a a' : Piece Y) (l : List (Piece Y × Piece Y)) :
    Δ (a.join (l.map Prod.fst)) (a'.join (l.map Prod.snd)) ≤
      Δ a a' + (l.map (fun p => Δ p.1 p.2)).sum := by
  induction l generalizing a a' with
  | nil => simp [join]
  | cons u l ih =>
    simp only [List.map_cons, join_cons, List.sum_cons]
    linarith [delta_append a (u.1.join (l.map Prod.fst)) a' (u.2.join (l.map Prod.snd)),
      ih u.1 u.2]

private theorem join_decomposition (a : Piece Y) (l : List (Piece Y)) {d : ℝ}
    (h : ∀ x ∈ (a.join l).word, ∀ y ∈ (a.join l).word, dist x y ≤ d) :
    0 ≤ (a.join l).length - ((a :: l).map length).sum ∧
      (a.join l).length - ((a :: l).map length).sum ≤ l.length * d := by
  induction l generalizing a with
  | nil => simp [join]
  | cons b l ih =>
    have hsub : ∀ ⦃x⦄, x ∈ (b.join l).word → x ∈ (a.join (b :: l)).word := by
      rw [join_cons, word_append]
      exact fun _ hx => List.mem_append_right _ hx
    obtain ⟨hl, hh⟩ := ih b fun x hx y hy => h x (hsub hx) y (hsub hy)
    have ha : a.last ∈ (a.join (b :: l)).word := by rw [join_cons, word_append]; exact List.mem_append_left _ a.last_mem
    have hb : (b.join l).first ∈ (a.join (b :: l)).word := hsub (b.join l).first_mem
    simp only [List.map_cons, List.sum_cons] at hl hh
    simp only [join_cons, length_append, List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ]
    exact ⟨by linarith [dist_nonneg (x := a.last) (y := (b.join l).first)], by linarith [h a.last ha _ hb]⟩

/-- Lemma E2.5(c); (a) and (b) are `delta_trans` and `delta_join`. -/
theorem delta_permute (a a' : Piece Y) (l l' : List (Piece Y)) {d : ℝ}
    (hp : (a :: l).Perm (a' :: l'))
    (hdiam : ∀ x ∈ (a.join l).word, ∀ y ∈ (a.join l).word, dist x y ≤ d) :
    Δ (a.join l) (a'.join l') ≤ ((a :: l).length + 1 : ℕ) * d := by
  have hpw := hp.flatMap (f := word) (g := word) (fun _ _ => List.Perm.refl _)
  rw [← word_join, ← word_join] at hpw
  obtain ⟨h₀,_⟩ := join_decomposition a l hdiam
  obtain ⟨_,h₁⟩ := join_decomposition a' l' (fun x hx y hy => hdiam x (hpw.mem_iff.mpr hx) y (hpw.mem_iff.mpr hy))
  have he := (hp.map length).sum_eq
  have hl := hp.length_eq
  simp only [List.length_cons] at hl ⊢
  have hlen : l.length = l'.length := by omega
  rw [← he, ← hlen] at h₁
  have hstart := hdiam _ (a.join l).first_mem _ (hpw.mem_iff.mpr (a'.join l').first_mem)
  have hend := hdiam _ (a.join l).last_mem _ (hpw.mem_iff.mpr (a'.join l').last_mem)
  unfold Δ
  push_cast
  linarith

end Piece

end DeterministicInsertion.Extension
