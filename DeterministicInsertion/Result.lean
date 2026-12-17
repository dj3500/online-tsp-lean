module

public import DeterministicInsertion.Competitive

/-! The competitive ratio of the actual persistent insertion state. -/

@[expose] public section

open Finset
open scoped BigOperators Classical

namespace DeterministicInsertion

variable {α β : Type*} [PseudoMetricSpace α] [PseudoMetricSpace β]

private theorem indexed_pathFrom {n : ℕ} (p : Fin (n + 1) → α) (b : α) :
    pathFrom (p 0) ((List.ofFn fun i : Fin n => p i.succ) ++ [b]) =
      (∑ i : Fin n, dist (p i.castSucc) (p i.succ)) + dist (p (Fin.last n)) b := by
  induction n with
  | zero => simp [pathFrom]
  | succ n ih =>
    rw [List.ofFn_succ, List.cons_append, pathFrom, Fin.sum_univ_succ]
    have h := ih (fun i => p i.succ)
    simp only [Fin.succ_last, Fin.succ_castSucc] at h
    change dist (p 0) (p (Fin.succ 0)) +
      pathFrom (p (Fin.succ 0)) ((List.ofFn fun i : Fin n => p i.succ.succ) ++ [b]) =
      dist (p 0) (p (Fin.succ 0)) + ∑ i : Fin n, dist (p i.succ.castSucc) (p i.succ.succ) +
        dist (p (Fin.last (n + 1))) b
    rw [h]
    ring

theorem listCycleLength_ofFn {n : ℕ} (p : Fin (n + 1) → α) :
    listCycleLength (List.ofFn p) = cycleLength p := by
  rw [List.ofFn_succ]
  exact indexed_pathFrom p (p 0)

theorem pathFrom_map_isometricOn (f : α → β) (a : α) (l : List α)
    (h : ∀ p ∈ a :: l, ∀ q ∈ a :: l, dist (f p) (f q) = dist p q) :
    pathFrom (f a) (l.map f) = pathFrom a l := by
  induction l generalizing a with
  | nil => rfl
  | cons p l ih =>
    simp only [List.map_cons, pathFrom]
    rw [h a (by simp) p (by simp), ih p (fun x hx y hy => h x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))]

theorem listCycleLength_map_isometricOn (f : α → β) (l : List α)
    (h : ∀ p ∈ l, ∀ q ∈ l, dist (f p) (f q) = dist p q) :
    listCycleLength (l.map f) = listCycleLength l := by
  cases l with
  | nil => rfl
  | cons a l =>
    change pathFrom (f a) (l.map f ++ [f a]) = pathFrom a (l ++ [a])
    rw [← show (l ++ [a]).map f = l.map f ++ [f a] by simp]
    have hmem {x : α} (hx : x ∈ a :: (l ++ [a])) : x ∈ a :: l := by
      simp only [List.mem_cons, List.mem_append] at hx ⊢
      tauto
    exact pathFrom_map_isometricOn f a _ (fun x hx y hy => h x (hmem hx) y (hmem hy))

theorem Runs.competitive {γ : Type*} [MetricSpace γ] {xs t : List γ} {s : State γ}
    (h : Runs xs s) (ht : List.Perm t xs) :
    listCycleLength s.tour ≤ competitiveConstant * listCycleLength t := by
  classical
  cases t with
  | nil =>
    have hf := (List.Perm.trans h.perm ht.symm).mem_iff (a := s.first)
    have hm : s.first ∈ s.tour := List.mem_map.mpr ⟨Entry.root s.first, s.root_mem, rfl⟩
    exact (List.not_mem_nil (hf.mp hm)).elim
  | cons a l =>
    let S := xs.toFinset
    let P : OfflineTour S := ⟨a, l, fun p => ht.mem_iff.trans List.mem_toFinset.symm⟩
    have hp (p : s.Node) : p.val.point ∈ S := List.mem_toFinset.mpr
      (h.perm.mem_iff.mp (List.mem_map.mpr ⟨p.val, State.mem_records.mp p.2, rfl⟩))
    let view := fun p : s.Node => distanceVertex S p.val.point
    let T := h.levelTree view (fun p q => distanceVertex_eq S (hp p))
    have hsite (p : s.Node) : T.point p ∈ P.frame.sites := P.mem_sites.mpr ⟨p.val.point, hp p, rfl⟩
    have hall (z : S → ℝ) (hz : z ∈ P.frame.sites) : ∃ p : s.Node, T.point p = z := by
      obtain ⟨x, hx, rfl⟩ := P.mem_sites.mp hz
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (h.perm.mem_iff.mpr (List.mem_toFinset.mp hx))
      exact ⟨⟨p, State.mem_records.mpr hp⟩, rfl⟩
    have hlen : 0 < s.entries.length := List.length_pos_of_mem s.root_mem
    let n := s.entries.length - 1
    have he : n + 1 = s.entries.length := by dsimp [n]; omega
    let tour : Fin (n + 1) → s.Node :=
      fun i => ⟨s.entries.get (Fin.cast he i), State.mem_records.mpr (List.get_mem _ _)⟩
    have hsurj : Function.Surjective tour := by
      intro p
      obtain ⟨i, hi⟩ := List.get_of_mem (State.mem_records.mp p.2)
      exact ⟨Fin.cast he.symm i, Subtype.ext (by simpa [tour] using hi)⟩
    have hord (i j : Fin (n + 1)) (hij : i < j) : T.key (tour i) < T.key (tour j) :=
      h.ordered.rel_get_of_lt (by exact hij)
    obtain ⟨Z, -, hcover, hweight⟩ := P.exceptional_nets
    have hcost := frame_cycle_competitive P.frame T hsite hall Z hcover hweight tour hsurj hord
    have hlist : List.ofFn (T.point ∘ tour) = s.tour.map (distanceVertex S) := by
      apply List.ext_getElem (by simp [State.tour, he])
      intro i hi hj
      simp only [List.getElem_ofFn, List.getElem_map, State.tour, Function.comp_apply]
      rfl
    have hiso : ∀ p ∈ s.tour, ∀ q ∈ s.tour, dist (distanceVertex S p) (distanceVertex S q) = dist p q :=
      fun _ hp _ _ => distanceVertex_eq S (List.mem_toFinset.mpr (h.perm.mem_iff.mp hp))
    rw [← listCycleLength_ofFn, hlist, listCycleLength_map_isometricOn _ _ hiso] at hcost
    exact hcost

theorem deterministic_insertion_competitive : CompetitiveBound :=
  ⟨competitiveConstant, competitiveConstant_pos, fun _ _ _ _ h _ ht => h.competitive ht⟩

end DeterministicInsertion
