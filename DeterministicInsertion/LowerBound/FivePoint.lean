module

public import DeterministicInsertion.LowerBound.Result

/-!
# Five points: no deterministic online algorithm is better than `5/4`-competitive

This file formalizes the five-point proof of Proposition `prop:lower-det` of the paper: for every
deterministic online algorithm `A` (`IsOnlineAlgorithm`) there are five requests on which the
tour of `A` has length `5`, while a shortest tour through them has length `4`
(`five_point_lower_bound`). Hence no deterministic online algorithm is `C`-competitive for any
`C < 5/4` (`no_deterministic_competitive_below_five_fourths`).

* **Four points** (`FourPoint`, `exists_tour_four`). The first four requests are at pairwise
  distance `1`. After their arrival, the tour of `A` is a cyclic order `(u, w, v, z)` of them; so
  `u` and `v` are not adjacent in it, and neither are `w` and `z`.
* **The fifth point** (`FivePoint u v`, `fiveInput`). The adversary adds a point `x`
  (`FivePoint.new`) at distance `1/2` from `u` and `v` and at distance `3/2` from `w` and `z`;
  this is a metric, in which the four first requests keep their distances (`dist_old_old`). All
  distances between distinct points lie in `{1/2, 1, 3/2}` (`FivePoint.dist_mem`).
* **Online** (`tour_firstFour`). Since `A` only uses distances, its tour of the first four
  requests in the five-point space is again `(u, w, v, z)`.
* **Every insertion costs `1`** (`listCycleLength_insert`, `listCycleLength_insert_new`).
  Inserting `x` into the gap between two cyclically consecutive points `a` and `b` of a tour
  increases its length by `d(a, x) + d(x, b) - d(a, b)`. Every gap of the tour `(u, w, v, z)`, of
  length `4`, lies between a point of `{u, v}` and a point of `{w, z}`, so every insertion
  increases the length by `1/2 + 3/2 - 1 = 1`, from `4` to `5`.
* **The optimum** (`optimalTour`, `listCycleLength_optimalTour`, `four_le_listCycleLength`). The
  tour `(u, x, v, w, z)` has length `1/2 + 1/2 + 1 + 1 + 1 = 4`. No tour through the five points
  is shorter: rotated to start at `x`, a tour visits the four first requests in some order
  `a, b, c, d`, so its length is `d(x, a) + 3 + d(d, x) ≥ 4`.
-/
@[expose] public section

namespace DeterministicInsertion.LowerBound

universe u

/-- The four entries of a list `[a, b, c, d]` without repetitions are distinct. -/
theorem ne_of_nodup_four {α : Type*} {a b c d : α} (h : [a, b, c, d].Nodup) :
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or, List.nodup_nil] at h
  tauto

/-! ### The first four requests -/

/-- Four points at pairwise distance `1`, labeled by `Fin 4`: the space of the first four
requests. -/
structure FourPoint : Type u where
  /-- The label of the point. -/
  label : Fin 4
  deriving DecidableEq

namespace FourPoint

/-- The metric of `FourPoint`: distinct points are at distance `1`. -/
noncomputable instance : MetricSpace FourPoint.{u} where
  dist p q := if p = q then 0 else 1
  dist_self p := by simp
  dist_comm p q := by
    by_cases h : p = q
    · simp [h]
    · simp [h, Ne.symm h]
  dist_triangle p q r := by
    show (if p = r then (0 : ℝ) else 1) ≤ (if p = q then 0 else 1) + (if q = r then 0 else 1)
    split_ifs <;> first | (norm_num; done) | simp_all
  eq_of_dist_eq_zero {p q} h := by
    by_contra hpq
    have h' : (if p = q then (0 : ℝ) else 1) = 0 := h
    simp [hpq] at h'

theorem dist_eq (p q : FourPoint.{u}) : dist p q = if p = q then 0 else 1 := rfl

end FourPoint

/-- The first four requests `p₀, p₁, p₂, p₃`: the points of `FourPoint`, in the order of their
labels. -/
def firstFour : List FourPoint.{u} := (List.finRange 4).map FourPoint.mk

theorem nodup_firstFour : firstFour.{u}.Nodup :=
  (List.nodup_finRange 4).map fun _ _ h => FourPoint.mk.inj h

theorem length_firstFour : firstFour.{u}.length = 4 := by simp [firstFour]

variable {A : ∀ {β : Type u} [MetricSpace β], List β → List β}

/-- **Four points.** After the arrival of the first four requests, the tour of an online
algorithm is a cyclic order `(u, w, v, z)` of the four points: a list of the four distinct
points. In this cyclic order, `u` and `v` are not adjacent, and neither are `w` and `z`. -/
theorem exists_tour_four (hA : IsOnlineAlgorithm A) :
    ∃ u w v z : FourPoint.{u}, A firstFour = [u, w, v, z] ∧ [u, w, v, z].Perm firstFour ∧
      [u, w, v, z].Nodup := by
  have hp := hA.perm firstFour.{u}
  obtain ⟨u, w, v, z, h⟩ := List.length_eq_four.1 (hp.length_eq.trans length_firstFour)
  rw [h] at hp
  exact ⟨u, w, v, z, h, hp, hp.nodup_iff.2 nodup_firstFour⟩

/-! ### The fifth point -/

/-- The five points of the example: the first four requests `old p`, for `p : FourPoint`, and the
fifth request `new`, the point `x` of the paper. The metric depends on the two points `u` and `v`
of `FourPoint` that are close to `new`. -/
inductive FivePoint (u v : FourPoint.{u}) : Type u
  /-- One of the first four requests. -/
  | old (p : FourPoint.{u})
  /-- The fifth request, the point `x` of the paper. -/
  | new
  deriving DecidableEq

namespace FivePoint

/-- The distance from the fifth point `x` to the first request `p`: `1/2` if `p` is `u` or `v`,
and `3/2` otherwise. -/
noncomputable def distNew (u v p : FourPoint.{u}) : ℝ := if p = u ∨ p = v then 1 / 2 else 3 / 2

theorem half_le_distNew (u v p : FourPoint.{u}) : 1 / 2 ≤ distNew u v p := by
  unfold distNew
  split_ifs <;> norm_num

/-- The distances in `FivePoint u v`: the first four requests keep their distances, and `x` is
at distance `distNew u v p` from `old p`. -/
noncomputable def dist5 {u v : FourPoint.{u}} : FivePoint u v → FivePoint u v → ℝ
  | old p, old q => dist p q
  | old p, new => distNew u v p
  | new, old q => distNew u v q
  | new, new => 0

/-- **The five points form a metric space**, for all `u` and `v`. The triangle inequality holds
since `x` is at distance `1/2` or `3/2` from every first request, and two such distances differ by
at most `1` and add up to at least `1`, the distance between distinct first requests. -/
noncomputable instance {u v : FourPoint.{u}} : MetricSpace (FivePoint u v) where
  dist := dist5
  dist_self x := by cases x <;> simp [dist5]
  dist_comm x y := by cases x <;> cases y <;> simp [dist5, dist_comm]
  dist_triangle x y z := by
    show dist5 x z ≤ dist5 x y + dist5 y z
    rcases x with p | _ <;> rcases y with q | _ <;> rcases z with r | _ <;>
      simp only [dist5, distNew, FourPoint.dist_eq] <;> (try split_ifs) <;>
      first | (norm_num; done) | simp_all
  eq_of_dist_eq_zero {x y} h := by
    have h' : dist5 x y = 0 := h
    rcases x with p | _ <;> rcases y with q | _
    · simp only [dist5, FourPoint.dist_eq] at h'
      split_ifs at h' with hpq
      · rw [hpq]
      · norm_num at h'
    · simp only [dist5, distNew] at h'
      split_ifs at h' <;> norm_num at h'
    · simp only [dist5, distNew] at h'
      split_ifs at h' <;> norm_num at h'
    · rfl

/-- The embedding `old` of the first four requests preserves their distances. -/
@[simp] theorem dist_old_old {u v : FourPoint.{u}} (p q : FourPoint.{u}) :
    dist (old p : FivePoint u v) (old q) = dist p q := rfl

@[simp] theorem dist_old_new {u v : FourPoint.{u}} (p : FourPoint.{u}) :
    dist (old p : FivePoint u v) new = distNew u v p := rfl

@[simp] theorem dist_new_old {u v : FourPoint.{u}} (p : FourPoint.{u}) :
    dist (new : FivePoint u v) (old p) = distNew u v p := rfl

/-- All distances between distinct points lie in `{1/2, 1, 3/2}`. -/
theorem dist_mem {u v : FourPoint.{u}} {x y : FivePoint u v} (h : x ≠ y) :
    dist x y ∈ ({1 / 2, 1, 3 / 2} : Set ℝ) := by
  rcases x with p | _ <;> rcases y with q | _
  · have hpq : p ≠ q := fun h' => h (h' ▸ rfl)
    simp [FourPoint.dist_eq, hpq]
  · simp only [dist_old_new, distNew]
    split_ifs <;> simp
  · simp only [dist_new_old, distNew]
    split_ifs <;> simp
  · exact absurd rfl h

end FivePoint

open FivePoint

/-- The input of the example: the four first requests, then `x`. -/
def fiveInput (u v : FourPoint.{u}) : List (FivePoint u v) := firstFour.map old ++ [new]

theorem length_fiveInput (u v : FourPoint.{u}) : (fiveInput u v).length = 5 := by
  simp [fiveInput, firstFour]

theorem nodup_fiveInput (u v : FourPoint.{u}) : (fiveInput u v).Nodup := by
  rw [fiveInput, List.nodup_append]
  refine ⟨nodup_firstFour.map fun _ _ h => FivePoint.old.inj h, List.nodup_singleton _, ?_⟩
  simp

/-- **Online.** In the five-point space, the tour of the algorithm on the first four requests is
its tour in `FourPoint`, relabeled by the embedding `old`: the embedding preserves distances, and
the algorithm only uses distances. So the tour of the first four requests does not depend on the
fifth point, which has not arrived yet. -/
theorem tour_firstFour (hA : IsOnlineAlgorithm A) (u v : FourPoint.{u}) :
    A (firstFour.map (old : FourPoint.{u} → FivePoint u v)) = (A firstFour).map old :=
  hA.only_distances old firstFour fun p _ q _ => dist_old_old p q

/-! ### Every insertion costs `1` -/

section Insert

variable {α : Type*} [PseudoMetricSpace α]

/-- **Inserting a point.** Inserting `x` between `l` and `r` into the tour `l ++ r` increases its
length by `defect a x b = d(a, x) + d(x, b) - d(a, b)`, where `a` and `b` are the two points of
the gap. Here `b` is the first point after the gap and `a` the last point before it, cyclically:
the tour rotated to start after the gap is `r ++ l = b :: s`, and it ends at `a = s.getLastD b`
(`a = b` if the tour has a single point). -/
theorem listCycleLength_insert (x b : α) {l r s : List α} (h : r ++ l = b :: s) :
    listCycleLength (l ++ x :: r) = listCycleLength (l ++ r) + defect (s.getLastD b) x b := by
  have h₁ : listCycleLength (l ++ x :: r) = listCycleLength (b :: (s ++ x :: [])) := by
    rw [listCycleLength_rotate, List.cons_append, h,
      show x :: b :: s = [x] ++ (b :: s) from rfl, listCycleLength_rotate]
    rfl
  have h₂ : listCycleLength (l ++ r) = listCycleLength (b :: (s ++ [])) := by
    rw [listCycleLength_rotate, h, List.append_nil]
  have h₃ := listCycleLength_insert_delta b x s []
  have e : s.reverse.headD b = s.getLastD b := by simp
  rw [e] at h₃
  rw [h₁, h₂]
  simp only [List.headD_nil] at h₃
  linarith

end Insert

namespace FivePoint

/-- Inserting `x` into a gap between a first request at distance `1/2` from `x` and one at
distance `3/2` from `x` costs `1/2 + 3/2 - 1 = 1`. The hypothesis says that exactly one of `a`
and `b` is `u` or `v`. -/
theorem defect_old_new_old {u v a b : FourPoint.{u}} (h : (a = u ∨ a = v) ↔ ¬(b = u ∨ b = v)) :
    defect (old a : FivePoint u v) new (old b) = 1 := by
  have hab : a ≠ b := by
    rintro rfl
    tauto
  simp only [defect, dist_old_new, dist_new_old, dist_old_old, FourPoint.dist_eq, ite_eq_right hab,
    distNew]
  by_cases ha : a = u ∨ a = v
  · rw [ite_eq_left ha, ite_eq_right (h.1 ha)]
    norm_num
  · rw [ite_eq_right ha, ite_eq_left (not_not.1 (mt h.2 ha))]
    norm_num

/-- The tour `(u, w, v, z)` of the four first requests has length `4`. -/
theorem listCycleLength_four {u w v z : FourPoint.{u}} (hd : [u, w, v, z].Nodup) :
    listCycleLength [(old u : FivePoint u v), old w, old v, old z] = 4 := by
  obtain ⟨huw, huv, huz, hwv, hwz, hvz⟩ := ne_of_nodup_four hd
  simp [listCycleLength, pathFrom, FourPoint.dist_eq, huw, hwv, hvz, Ne.symm huz]
  norm_num

/-- **Every insertion costs `1`.** Let `(u, w, v, z)` be the tour of the four first requests,
where `x` is at distance `1/2` from `u` and `v` and at distance `3/2` from `w` and `z`. Every gap
of this tour, `(u, w)`, `(w, v)`, `(v, z)`, or `(z, u)`, lies between a point of `{u, v}` and a
point of `{w, z}`, so inserting `x` into it increases the length by `1`
(`listCycleLength_insert`, `defect_old_new_old`), from `4` (`listCycleLength_four`) to `5`. -/
theorem listCycleLength_insert_new {u w v z : FourPoint.{u}} (hd : [u, w, v, z].Nodup)
    {l r : List (FivePoint u v)} (h : l ++ r = [old u, old w, old v, old z]) :
    listCycleLength (l ++ new :: r) = 5 := by
  have h₄ := listCycleLength_four hd
  have key (b : FivePoint u v) (s : List (FivePoint u v)) (hs : r ++ l = b :: s)
      (hb : defect (s.getLastD b) new b = 1) : listCycleLength (l ++ new :: r) = 5 := by
    rw [listCycleLength_insert new b hs, h, h₄, hb]
    norm_num
  obtain ⟨huw, huv, huz, hwv, hwz, hvz⟩ := ne_of_nodup_four hd
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, l⟩⟩⟩⟩⟩ <;>
    simp only [List.nil_append, List.cons_append, List.cons.injEq, reduceCtorEq, and_false] at h
  · -- the gap `(z, u)`, before the first point
    subst h
    refine key (old u) [old w, old v, old z] rfl (defect_old_new_old ?_)
    simp [Ne.symm huz, Ne.symm hvz]
  · -- the gap `(u, w)`
    obtain ⟨rfl, rfl⟩ := h
    refine key (old w) [old v, old z, old u] rfl (defect_old_new_old ?_)
    simp [Ne.symm huw, hwv]
  · -- the gap `(w, v)`
    obtain ⟨rfl, rfl, rfl⟩ := h
    refine key (old v) [old z, old u, old w] rfl (defect_old_new_old ?_)
    simp [Ne.symm huw, hwv]
  · -- the gap `(v, z)`
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    refine key (old z) [old u, old w, old v] rfl (defect_old_new_old ?_)
    simp [Ne.symm huz, Ne.symm hvz]
  · -- the gap `(z, u)`, after the last point
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
    refine key (old u) [old w, old v, old z] rfl (defect_old_new_old ?_)
    simp [Ne.symm huz, Ne.symm hvz]

end FivePoint

/-! ### The optimum -/

/-- The tour `(u, x, v, w, z)` of the five points. -/
def optimalTour (u w v z : FourPoint.{u}) : List (FivePoint u v) :=
  [old u, new, old v, old w, old z]

/-- The tour `(u, x, v, w, z)` visits the five requests, if `(u, w, v, z)` is an order of the four
first requests. -/
theorem optimalTour_perm {u w v z : FourPoint.{u}} (h : [u, w, v, z].Perm firstFour) :
    (optimalTour u w v z).Perm (fiveInput u v) :=
  (List.Perm.cons _ ((List.perm_append_singleton _ _).symm.trans (List.Perm.swap _ _ _))).trans
    ((h.map old).append_right [new])

/-- The tour `(u, x, v, w, z)` has length `1/2 + 1/2 + 1 + 1 + 1 = 4`. -/
theorem listCycleLength_optimalTour {u w v z : FourPoint.{u}} (hd : [u, w, v, z].Nodup) :
    listCycleLength (optimalTour u w v z) = 4 := by
  obtain ⟨huw, huv, huz, hwv, hwz, hvz⟩ := ne_of_nodup_four hd
  simp [optimalTour, listCycleLength, pathFrom, FourPoint.dist_eq, distNew, Ne.symm hwv, hwz,
    Ne.symm huz]
  norm_num

/-- **No tour is shorter.** Every tour through the five points has length at least `4`. Rotated
to start at `x`, it visits the four first requests in some order `a, b, c, d`, and its length is
`d(x, a) + d(a, b) + d(b, c) + d(c, d) + d(d, x) ≥ 1/2 + 1 + 1 + 1 + 1/2`. -/
theorem four_le_listCycleLength {u v : FourPoint.{u}} {t : List (FivePoint u v)}
    (ht : t.Perm (fiveInput u v)) : 4 ≤ listCycleLength t := by
  obtain ⟨l, r, rfl⟩ := List.append_of_mem (ht.mem_iff.2 (by simp [fiveInput]) : new ∈ t)
  rw [listCycleLength_rotate, List.cons_append]
  -- The other points, in the order of the tour after `x`, are the four first requests.
  have hs : (r ++ l).Perm (firstFour.map old) := by
    have h₁ := List.perm_middle.symm.trans (ht.trans (List.perm_append_singleton _ _))
    exact List.perm_append_comm.trans ((List.perm_cons _).1 h₁)
  have hnd := hs.nodup_iff.2 (nodup_firstFour.map fun _ _ h => FivePoint.old.inj h)
  obtain ⟨a, b, c, d, habcd⟩ :=
    List.length_eq_four.1 (hs.length_eq.trans (by simp [length_firstFour]))
  rw [habcd] at hs hnd ⊢
  have hold (y : FivePoint u v) (hy : y ∈ [a, b, c, d]) : ∃ p, y = old p := by
    obtain ⟨p, -, rfl⟩ := List.mem_map.1 (hs.mem_iff.1 hy)
    exact ⟨p, rfl⟩
  obtain ⟨a, rfl⟩ := hold a (by simp)
  obtain ⟨b, rfl⟩ := hold b (by simp)
  obtain ⟨c, rfl⟩ := hold c (by simp)
  obtain ⟨d, rfl⟩ := hold d (by simp)
  obtain ⟨hab, -, -, hbc, -, hcd⟩ := ne_of_nodup_four hnd
  have ha := half_le_distNew u v a
  have hd := half_le_distNew u v d
  simp only [listCycleLength, pathFrom, List.cons_append, List.nil_append, dist_new_old,
    dist_old_old, dist_old_new, FourPoint.dist_eq, ite_eq_right (fun h => hab (congrArg _ h)),
    ite_eq_right (fun h => hbc (congrArg _ h)), ite_eq_right (fun h => hcd (congrArg _ h))]
  linarith

/-! ### The lower bound -/

/-- **No deterministic online algorithm is better than `5/4`-competitive** (Proposition
`prop:lower-det`, five-point proof). For every deterministic online algorithm `A` there are a
metric space, an input `xs` of five distinct requests in it, with all distances between them in
`{1/2, 1, 3/2}`, and a shortest tour `t` through them, of length `4`, such that the tour of `A`
on `xs` has length `5`.

The space is `FivePoint u v` and the input `fiveInput u v`: the four first requests, at pairwise
distance `1`, then the point `x`, at distance `1/2` from the points `u` and `v` that are not
adjacent in the tour `(u, w, v, z)` of `A` on the first four requests (`exists_tour_four`), and at
distance `3/2` from `w` and `z`. The tour of `A` on the first four requests is the same in this
space (`tour_firstFour`), so `A` inserts `x` into one of its gaps, which costs `1`
(`listCycleLength_insert_new`). The shortest tour is `(u, x, v, w, z)` (`optimalTour`). -/
theorem five_point_lower_bound (A : ∀ {β : Type u} [MetricSpace β], List β → List β)
    (hA : IsOnlineAlgorithm A) :
    ∃ (β : Type u) (_ : MetricSpace β) (xs t : List β), xs.length = 5 ∧ xs.Nodup ∧
      (∀ a ∈ xs, ∀ b ∈ xs, a ≠ b → dist a b ∈ ({1 / 2, 1, 3 / 2} : Set ℝ)) ∧
      t.Perm xs ∧ listCycleLength t = 4 ∧
      (∀ t' : List β, t'.Perm xs → listCycleLength t ≤ listCycleLength t') ∧
      listCycleLength (A xs) = 5 := by
  obtain ⟨u, w, v, z, hT, hp, hd⟩ := exists_tour_four hA
  refine ⟨FivePoint u v, inferInstance, fiveInput u v, optimalTour u w v z, length_fiveInput u v,
    nodup_fiveInput u v, fun a _ b _ hab => FivePoint.dist_mem hab, optimalTour_perm hp,
    listCycleLength_optimalTour hd,
    fun t' ht' => (listCycleLength_optimalTour hd).trans_le (four_le_listCycleLength ht'), ?_⟩
  -- The algorithm inserts `x` into a gap of its tour `(u, w, v, z)` of the first four requests.
  obtain ⟨l, r, h₁, h₂⟩ := hA.legal (firstFour.map (old : FourPoint.{u} → FivePoint u v)) new
  rw [tour_firstFour hA, hT] at h₁
  rw [fiveInput, h₂]
  exact listCycleLength_insert_new hd h₁.symm

/-- **No deterministic online algorithm is better than `5/4`-competitive.** For every `C < 5/4`
and every deterministic online algorithm `A`, there are a metric space, an input `xs` in it, and
a tour `t` through the requests of `xs` such that the tour of `A` on `xs` is longer than `C`
times `t` (`five_point_lower_bound`: `5 > 4 C`). -/
theorem no_deterministic_competitive_below_five_fourths {C : ℝ} (hC : C < 5 / 4)
    (A : ∀ {β : Type u} [MetricSpace β], List β → List β) (hA : IsOnlineAlgorithm A) :
    ∃ (β : Type u) (_ : MetricSpace β) (xs t : List β), t.Perm xs ∧
      C * listCycleLength t < listCycleLength (A xs) := by
  obtain ⟨β, _, xs, t, -, -, -, ht, h₄, -, h₅⟩ := five_point_lower_bound A hA
  exact ⟨β, inferInstance, xs, t, ht, by rw [h₄, h₅]; linarith⟩

end DeterministicInsertion.LowerBound
