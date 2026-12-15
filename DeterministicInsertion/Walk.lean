module

public import DeterministicInsertion.Cost
public import Mathlib.Topology.MetricSpace.Pseudo.Pi

/-!
# A closed traversal in a metric extension

The coordinates of a vertex are its distances to the requests. Along an edge the
coordinate for site `z` is the minimum of the two distances obtained via its endpoints.
This realizes precisely the vertex-to-edge distances used by the empty-stretch charge.
-/

@[expose] public section

open Set

namespace DeterministicInsertion

variable {α : Type*} [PseudoMetricSpace α]

noncomputable def distanceVertex (S : Finset α) (x : α) : S → ℝ :=
  fun z => dist x z

noncomputable def distanceEdge (S : Finset α) (a b : α) (t : ℝ) : S → ℝ :=
  fun z => min (dist a z + t) (dist b z + dist a b - t)

theorem distanceVertex_le (S : Finset α) (a b : α) :
    dist (distanceVertex S a) (distanceVertex S b) ≤ dist a b := by
  apply (dist_pi_le_iff dist_nonneg).mpr
  intro z
  simpa only [Real.dist_eq, distanceVertex] using abs_dist_sub_le a b (↑z : α)

theorem distanceVertex_eq (S : Finset α) {a b : α} (ha : a ∈ S) :
    dist (distanceVertex S a) (distanceVertex S b) = dist a b := by
  refine le_antisymm (distanceVertex_le S a b) ?_
  have h := dist_le_pi_dist (distanceVertex S a) (distanceVertex S b) ⟨a, ha⟩
  simpa only [distanceVertex, Real.dist_eq, dist_self, zero_sub, abs_neg, abs_of_nonneg dist_nonneg,
    dist_comm b a] using h

@[simp] theorem distanceEdge_left (S : Finset α) (a b : α) :
    distanceEdge S a b 0 = distanceVertex S a := by
  funext z
  simp only [distanceEdge, distanceVertex, add_zero, sub_zero]
  exact min_eq_left (by linarith [dist_triangle a b (↑z : α)])

@[simp] theorem distanceEdge_right (S : Finset α) (a b : α) :
    distanceEdge S a b (dist a b) = distanceVertex S b := by
  funext z
  simp only [distanceEdge, distanceVertex, add_sub_cancel_right]
  exact min_eq_right (by linarith [dist_triangle b a (↑z : α), dist_comm a b])

private theorem distanceEdge_coord_le (S : Finset α) (a b : α) (s t : ℝ) (z : S) :
    distanceEdge S a b s z ≤ distanceEdge S a b t z + |s - t| := by
  unfold distanceEdge
  rcases le_total (dist a z + t) (dist b z + dist a b - t) with h | h
  · rw [min_eq_left h]
    linarith [min_le_left (dist a z + s) (dist b z + dist a b - s), le_abs_self (s - t)]
  · rw [min_eq_right h]
    linarith [min_le_right (dist a z + s) (dist b z + dist a b - s), neg_abs_le (s - t)]

theorem distanceEdge_lipschitz (S : Finset α) (a b : α) (s t : ℝ) :
    dist (distanceEdge S a b s) (distanceEdge S a b t) ≤ |s - t| := by
  apply (dist_pi_le_iff (abs_nonneg _)).mpr
  intro z
  rw [Real.dist_eq]
  have h := distanceEdge_coord_le S a b t s z
  rw [abs_sub_comm t s] at h
  exact abs_le.mpr ⟨by linarith, by linarith [distanceEdge_coord_le S a b s t z]⟩

theorem distanceVertex_edge (S : Finset α) {z a b : α} (hz : z ∈ S) {t : ℝ}
    (ht : t ∈ Icc 0 (dist a b)) :
    dist (distanceVertex S z) (distanceEdge S a b t) =
      min (dist z a + t) (dist z b + dist a b - t) := by
  have hl := distanceEdge_lipschitz S a b 0 t
  rw [distanceEdge_left, zero_sub, abs_neg, abs_of_nonneg ht.1] at hl
  have hr := distanceEdge_lipschitz S a b (dist a b) t
  rw [distanceEdge_right, abs_of_nonneg (sub_nonneg.mpr ht.2)] at hr
  refine le_antisymm (le_min ?_ ?_) ?_
  · linarith [dist_triangle (distanceVertex S z) (distanceVertex S a) (distanceEdge S a b t),
      distanceVertex_le S z a]
  · linarith [dist_triangle (distanceVertex S z) (distanceVertex S b) (distanceEdge S a b t),
      distanceVertex_le S z b]
  · have h := dist_le_pi_dist (distanceVertex S z) (distanceEdge S a b t) ⟨z, hz⟩
    change dist (dist z z) (min (dist a z + t) (dist b z + dist a b - t)) ≤ _ at h
    rw [Real.dist_eq, dist_self, zero_sub, abs_neg,
      abs_of_nonneg (le_min (by linarith [dist_nonneg (x := a) (y := z), ht.1])
        (by linarith [dist_nonneg (x := b) (y := z), ht.2])), dist_comm a z, dist_comm b z] at h
    exact h

noncomputable def walkFrom (S : Finset α) (a : α) : List α → ℝ → (S → ℝ)
  | [], _ => distanceVertex S a
  | b :: rest, t =>
    if t ≤ dist a b then distanceEdge S a b t else walkFrom S b rest (t - dist a b)

@[simp] theorem walkFrom_start (S : Finset α) (a : α) (l : List α) :
    walkFrom S a l 0 = distanceVertex S a := by
  cases l with
  | nil => rfl
  | cons b l => simp [walkFrom, dist_nonneg]

theorem walkFrom_shift (S : Finset α) (a b : α) (l : List α) {t : ℝ} (ht : 0 ≤ t) :
    walkFrom S a (b :: l) (dist a b + t) = walkFrom S b l t := by
  rcases ht.eq_or_lt with ht | ht
  · simp [← ht, walkFrom]
  · rw [walkFrom, ite_eq_right (by linarith)]
    congr 1
    ring

theorem walkFrom_dist (S : Finset α) (a : α) (l : List α) (s t : ℝ) :
    dist (walkFrom S a l s) (walkFrom S a l t) ≤ |s - t| := by
  induction l generalizing a s t with
  | nil => simp [walkFrom]
  | cons b l ih =>
    wlog hst : s ≤ t generalizing s t
    · rw [dist_comm, abs_sub_comm]
      exact this t s (le_of_not_ge hst)
    rw [abs_of_nonpos (sub_nonpos.mpr hst)]
    by_cases hs : s ≤ dist a b
    · by_cases ht : t ≤ dist a b
      · simp only [walkFrom, ite_eq_left hs, ite_eq_left ht]
        linarith only [distanceEdge_lipschitz S a b s t, abs_of_nonpos (sub_nonpos.mpr hst)]
      · simp only [walkFrom, ite_eq_left hs, ite_eq_right ht]
        have h₀ := distanceEdge_lipschitz S a b s (dist a b)
        rw [distanceEdge_right, abs_of_nonpos (sub_nonpos.mpr hs)] at h₀
        have h₁ := ih b 0 (t - dist a b)
        rw [walkFrom_start, zero_sub, abs_neg, abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge ht))] at h₁
        linarith [dist_triangle (distanceEdge S a b s) (distanceVertex S b)
          (walkFrom S b l (t - dist a b))]
    · have ht : ¬ t ≤ dist a b := by linarith [lt_of_not_ge hs]
      simp only [walkFrom, ite_eq_right hs, ite_eq_right ht]
      have h := ih b (s - dist a b) (t - dist a b)
      rw [abs_of_nonpos (by linarith : s - dist a b - (t - dist a b) ≤ 0)] at h
      linarith

theorem walkFrom_continuous (S : Finset α) (a : α) (l : List α) :
    Continuous (walkFrom S a l) := by
  apply LipschitzWith.continuous (K := 1)
  rw [lipschitzWith_iff_dist_le_mul]
  simpa only [NNReal.coe_one, one_mul, Real.dist_eq] using walkFrom_dist S a l

theorem pathFrom_nonneg (a : α) (l : List α) : 0 ≤ pathFrom a l := by
  induction l generalizing a with
  | nil => rfl
  | cons b l ih => exact add_nonneg dist_nonneg (ih b)

theorem walkFrom_reaches (S : Finset α) (a : α) (l : List α) {z : α}
    (hz : z ∈ a :: l) : distanceVertex S z ∈ walkFrom S a l '' Icc 0 (pathFrom a l) := by
  induction l generalizing a with
  | nil =>
    have he := List.mem_singleton.mp hz
    subst z
    exact ⟨0, ⟨le_rfl, le_rfl⟩, walkFrom_start S a []⟩
  | cons b l ih =>
    rcases List.mem_cons.mp hz with rfl | hz
    · exact ⟨0, ⟨le_rfl, pathFrom_nonneg z _⟩, walkFrom_start S z _⟩
    · obtain ⟨t, ht, h⟩ := ih b hz
      exact ⟨dist a b + t, ⟨add_nonneg dist_nonneg ht.1, add_le_add (le_refl _) ht.2⟩,
        (walkFrom_shift S a b l ht.1).trans h⟩

theorem walkFrom_finish (S : Finset α) (a : α) (l : List α) :
    walkFrom S a l (pathFrom a l) = distanceVertex S (l.reverse.headD a) := by
  induction l generalizing a with
  | nil => rfl
  | cons b l ih =>
    change walkFrom S a (b :: l) (dist a b + pathFrom b l) = _
    rw [walkFrom_shift S a b l (pathFrom_nonneg b l), ih, List.reverse_cons]
    cases l.reverse <;> rfl

def walkEdges (a : α) : List α → List (α × α)
  | [] => []
  | b :: l => (a, b) :: walkEdges b l

omit [PseudoMetricSpace α] in
theorem mem_walkEdges {a : α} {l : List α} {e : α × α} (he : e ∈ walkEdges a l) :
    e.1 ∈ a :: l ∧ e.2 ∈ a :: l := by
  induction l generalizing a with
  | nil => simp [walkEdges] at he
  | cons b l ih =>
    rcases List.mem_cons.mp he with rfl | he
    · simp
    · exact ⟨List.mem_cons_of_mem _ (ih he).1, List.mem_cons_of_mem _ (ih he).2⟩

theorem walkEdges_length_sum (a : α) (l : List α) :
    ((walkEdges a l).map fun e => dist e.1 e.2).sum = pathFrom a l := by
  induction l generalizing a with
  | nil => rfl
  | cons b l ih => simp only [walkEdges, List.map_cons, List.sum_cons, ih, pathFrom]

theorem walkFrom_on_edge (S : Finset α) (a : α) (l : List α) {t : ℝ}
    (ht : t ∈ Icc 0 (pathFrom a l)) :
    (∃ z ∈ a :: l, walkFrom S a l t = distanceVertex S z) ∨
      ∃ e ∈ walkEdges a l, ∃ u ∈ Icc 0 (dist e.1 e.2),
        walkFrom S a l t = distanceEdge S e.1 e.2 u := by
  induction l generalizing a t with
  | nil => exact Or.inl ⟨a, by simp, rfl⟩
  | cons b l ih =>
    by_cases h : t ≤ dist a b
    · exact Or.inr ⟨(a, b), by simp [walkEdges], t, ⟨ht.1, h⟩, by simp [walkFrom, h]⟩
    · have hmem : t - dist a b ∈ Icc 0 (pathFrom b l) :=
        ⟨sub_nonneg.mpr (le_of_not_ge h), sub_le_iff_le_add.mpr (by simpa [pathFrom, add_comm] using ht.2)⟩
      rcases ih b hmem with ⟨z, hz, he⟩ | ⟨e, he, u, hu, heq⟩
      · exact Or.inl ⟨z, List.mem_cons_of_mem _ hz, by simpa [walkFrom, h] using he⟩
      · exact Or.inr ⟨e, List.mem_cons_of_mem _ he, u, hu, by simpa [walkFrom, h] using heq⟩

end DeterministicInsertion
