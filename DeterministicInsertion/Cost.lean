module

public import DeterministicInsertion.Charges

/-! Tour lengths, shortcut savings, and the formal target for distinct arrivals. -/

@[expose] public section

open Set
open scoped BigOperators

namespace DeterministicInsertion

variable {α : Type*} [PseudoMetricSpace α]

noncomputable def pathFrom (a : α) : List α → ℝ
  | [] => 0
  | b :: rest => dist a b + pathFrom b rest

noncomputable def listCycleLength : List α → ℝ
  | [] => 0
  | a :: rest => pathFrom a (rest ++ [a])

theorem pathFrom_split (a b : α) (l r : List α) :
    pathFrom a (l ++ b :: r) = pathFrom a (l ++ [b]) + pathFrom b r := by
  induction l generalizing a with
  | nil => simp [pathFrom]
  | cons x l ih => simp only [List.cons_append, pathFrom, ih, add_assoc]

theorem dist_le_pathFrom (a b : α) (l : List α) :
    dist a b ≤ pathFrom a (l ++ [b]) := by
  induction l generalizing a with
  | nil => simp [pathFrom]
  | cons x l ih =>
    exact (dist_triangle a x b).trans (add_le_add (le_refl _) (ih x))

theorem pathFrom_insert_delta (a b x : α) (l r : List α) :
    pathFrom a ((l ++ x :: r) ++ [b]) - pathFrom a ((l ++ r) ++ [b]) =
      defect (l.reverse.headD a) x (r.headD b) := by
  induction l generalizing a with
  | nil =>
    cases r with
    | nil => simp [pathFrom, defect]
    | cons y r => simp [pathFrom, defect]; ring
  | cons y l ih =>
    have hlast : ((y :: l).reverse).headD a = l.reverse.headD y := by
      rw [List.reverse_cons]
      cases l.reverse <;> rfl
    rw [hlast]
    simp only [List.cons_append, pathFrom]
    linarith [ih y]

theorem listCycleLength_insert_delta (p x : α) (l r : List α) :
    listCycleLength (p :: (l ++ x :: r)) - listCycleLength (p :: (l ++ r)) =
      defect (l.reverse.headD p) x (r.headD p) :=
  pathFrom_insert_delta p p x l r

theorem merged_run_saving (a p x : α) (l r : List α) :
    defect a p x ≤ pathFrom a (l ++ p :: r ++ [x]) - pathFrom a [x] := by
  simp only [List.append_assoc, List.cons_append]
  rw [pathFrom_split a p l (r ++ [x])]
  have hl := dist_le_pathFrom a p l
  have hr := dist_le_pathFrom p x r
  simp only [pathFrom, defect] at *
  linarith

theorem rounded_defect_saving {R : ℝ} (hR : 0 < R) {a p x a' p' x' : α}
    (hdefect : ε * R / 100 < defect a p x)
    (ha : dist a a' ≤ ε * R / 10000) (hp : dist p p' ≤ ε * R / 10000)
    (hx : dist x x' ≤ ε * R / 10000) (l r : List α) :
    ε * R / 200 ≤ pathFrom a' (l ++ p' :: r ++ [x']) - pathFrom a' [x'] := by
  have h₀ := defect_displacement a p x a' p' x'
  have h₁ := merged_run_saving a' p' x' l r
  linarith [mul_pos ε_pos hR]

theorem pathFrom_displacement (a a' b b' : α) (l : List (α × α)) :
    pathFrom a (l.map Prod.fst ++ [b]) ≤ pathFrom a' (l.map Prod.snd ++ [b']) +
      dist a a' + 2 * (l.map (fun p => dist p.1 p.2)).sum + dist b b' := by
  induction l generalizing a a' with
  | nil =>
    simp only [List.map_nil, List.nil_append, pathFrom, List.sum_nil, mul_zero, add_zero]
    have h := dist_triangle4 a a' b' b
    rw [dist_comm b' b] at h
    linarith
  | cons p l ih =>
    simp only [List.map_cons, List.cons_append, List.sum_cons, pathFrom]
    have h := dist_triangle4 a a' p.2 p.1
    rw [dist_comm p.2 p.1] at h
    linarith [ih p.1 p.2]

theorem listCycleLength_le_pathFrom_closed (a : α) (l : List α) :
    listCycleLength l ≤ pathFrom a (l ++ [a]) := by
  cases l with
  | nil => simp [listCycleLength, pathFrom]
  | cons x l =>
    have h := pathFrom_displacement x x x a (l.map fun y => (y, y))
    simp [List.map_map, Function.comp_def] at h
    simp only [listCycleLength, List.cons_append, pathFrom]
    linarith [dist_comm x a]

private theorem timed_path_bound {γ : ℝ → α} {L a b : ℝ}
    (hγ : ∀ t ∈ Icc (0 : ℝ) L, ∀ u ∈ Icc (0 : ℝ) L, dist (γ t) (γ u) ≤ |t - u|)
    (ha : 0 ≤ a) (hb : b ≤ L) (hab : a ≤ b) (l : List ℝ)
    (hlo : ∀ t ∈ l, a ≤ t) (hhi : ∀ t ∈ l, t ≤ b) (hs : l.Pairwise (· ≤ ·)) :
    pathFrom (γ a) (l.map γ ++ [γ b]) ≤ b - a := by
  induction l generalizing a with
  | nil =>
    have h := hγ a ⟨ha, hab.trans hb⟩ b ⟨ha.trans hab, hb⟩
    simpa [pathFrom, abs_of_nonpos (sub_nonpos.mpr hab)] using h
  | cons t l ih =>
    have hat := hlo t (by simp)
    have htb := hhi t (by simp)
    have h := hγ a ⟨ha, hab.trans hb⟩ t ⟨ha.trans hat, htb.trans hb⟩
    rw [abs_of_nonpos (sub_nonpos.mpr hat)] at h
    have ht := List.pairwise_cons.mp hs
    have hrest := ih (ha.trans hat) htb ht.1 (fun u hu => hhi u (List.mem_cons_of_mem _ hu)) ht.2
    simp only [List.map_cons, List.cons_append, pathFrom]
    linarith

theorem marked_polygon_length {γ : ℝ → α} {L : ℝ} (hL : 0 ≤ L) (hclose : γ 0 = γ L)
    (hγ : ∀ t ∈ Icc (0 : ℝ) L, ∀ u ∈ Icc (0 : ℝ) L, dist (γ t) (γ u) ≤ |t - u|)
    (marks : List (ℝ × α)) (hm : ∀ m ∈ marks, m.1 ∈ Icc 0 L)
    (hs : (marks.map Prod.fst).Pairwise (· ≤ ·)) :
    listCycleLength (marks.map Prod.snd) ≤
      L + 2 * (marks.map (fun m => dist m.2 (γ m.1))).sum := by
  have h₀ := timed_path_bound hγ (le_refl (0 : ℝ)) (le_refl L) hL (marks.map Prod.fst)
    (fun t ht => by obtain ⟨m, hmm, rfl⟩ := List.mem_map.mp ht; exact (hm m hmm).1)
    (fun t ht => by obtain ⟨m, hmm, rfl⟩ := List.mem_map.mp ht; exact (hm m hmm).2) hs
  have h₁ := pathFrom_displacement (γ 0) (γ 0) (γ 0) (γ L)
    (marks.map fun m => (m.2, γ m.1))
  simp only [List.map_map, Function.comp_def, dist_self, hclose.symm, add_zero, sub_zero] at h₀ h₁
  exact (listCycleLength_le_pathFrom_closed (γ 0) (marks.map Prod.snd)).trans (by linarith)

/-- The competitiveness target for distinct requests, stated against every offline tour.
The best of the finitely many offline permutations is the optimum. -/
def CompetitiveBound : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (β : Type*) [MetricSpace β] (xs : List β) (s : State β),
    Runs xs s → ∀ t : List β, List.Perm t xs →
      listCycleLength s.tour ≤ C * listCycleLength t

end DeterministicInsertion
