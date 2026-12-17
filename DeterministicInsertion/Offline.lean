module

public import DeterministicInsertion.Walk
public import DeterministicInsertion.Bends
public import DeterministicInsertion.Finish

/-! The tour curve of an offline tour, regular sites, and the budget for exceptional sites
(Definition `def:regular`, Lemma `lem:empty`, and Theorem `thm:exceptional` of the paper). -/

@[expose] public section

open Set Finset
open scoped BigOperators

namespace DeterministicInsertion

variable {α : Type*} [PseudoMetricSpace α]

structure OfflineTour (S : Finset α) where
  first : α
  rest : List α
  vertices : ∀ x, x ∈ first :: rest ↔ x ∈ S

namespace OfflineTour

variable {S : Finset α} (P : OfflineTour S)

def closedTail : List α := P.rest ++ [P.first]

noncomputable def length : ℝ := pathFrom P.first P.closedTail

noncomputable def walk : ℝ → (S → ℝ) := walkFrom S P.first P.closedTail

noncomputable def sites (_P : OfflineTour S) : Finset (S → ℝ) := by
  classical
  exact S.image (distanceVertex S)

theorem length_nonneg : 0 ≤ P.length := pathFrom_nonneg _ _

theorem distance_le_time (x y : ℝ) : dist (P.walk x) (P.walk y) ≤ |x - y| :=
  walkFrom_dist _ _ _ _ _

theorem continuous : Continuous P.walk := walkFrom_continuous _ _ _

theorem closed : P.walk 0 = P.walk P.length := by
  unfold walk length
  rw [walkFrom_start, walkFrom_finish]
  simp [closedTail, List.reverse_append]

theorem mem_sites {z : S → ℝ} : z ∈ P.sites ↔ ∃ x ∈ S, distanceVertex S x = z := by
  classical
  exact mem_image

theorem sites_in_walk : (↑P.sites : Set (S → ℝ)) ⊆ P.walk '' Icc 0 P.length := by
  intro z hz
  obtain ⟨x, hx, rfl⟩ := P.mem_sites.mp hz
  have h := (P.vertices x).mpr hx
  exact walkFrom_reaches S P.first P.closedTail
    (by rw [closedTail, ← List.cons_append]; exact List.mem_append_left _ h)

omit [PseudoMetricSpace α] in
theorem mem_closedTail {x : α} (h : x ∈ P.first :: P.closedTail) : x ∈ S := by
  apply (P.vertices _).mp
  rw [closedTail, ← List.cons_append, List.mem_append] at h
  rcases h with h | h
  · exact h
  · rw [List.mem_singleton.mp h]
    exact List.mem_cons_self

def DenseAt (z : S → ℝ) (R : ℝ) : Prop :=
  ∀ y ∈ tourBall P.walk P.length z (256 * R), ∃ q ∈ P.sites, dist y q ≤ ε * R

def Regular (z : S → ℝ) (R : ℝ) : Prop :=
  ∃ f, RegularAt P.walk P.length (↑P.sites) z R f

theorem regular_of_conditions {z : S → ℝ} {R : ℝ}
    (hstart : 1024 * R < dist z (P.walk 0))
    (hb : BallDefectBound P.walk P.length z (1024 * R) (ε * R / 100))
    (hc : ∃ f, ChartOn f (tourBall P.walk P.length z (256 * R)) (ε * R))
    (hd : P.DenseAt z R) : P.Regular z R := by
  obtain ⟨f, hf⟩ := hc
  refine ⟨fun x => f x - f z, hstart, hb, ?_, sub_self _, hd⟩
  intro x hx y hy
  simpa only [sub_sub_sub_cancel_right] using hf hx hy

private theorem long_edge_of_not_dense {z : S → ℝ} (hz : z ∈ P.sites) {R : ℝ} (hR : 0 < R)
    (h : ¬ P.DenseAt z R) :
    ∃ e ∈ walkEdges P.first P.closedTail, 2 * ε * R < dist e.1 e.2 ∧
      ∃ side : Bool, dist z (distanceVertex S (if side then e.1 else e.2)) ≤ 256 * R := by
  obtain ⟨x, hx, rfl⟩ := P.mem_sites.mp hz
  obtain ⟨q, hq, hfar⟩ : ∃ q ∈ tourBall P.walk P.length (distanceVertex S x) (256 * R),
      ∀ p ∈ P.sites, ε * R < dist q p := by
    by_contra! hh
    exact h hh
  obtain ⟨t, ht, hqt⟩ := hq.1
  have hnear := hq.2
  change dist q (distanceVertex S x) ≤ 256 * R at hnear
  rw [← hqt] at hfar hnear
  rcases walkFrom_on_edge S P.first P.closedTail ht with ⟨a, ha, he⟩ | ⟨e, he, u, hu, heq⟩
  · change P.walk t = _ at he
    rw [he] at hfar
    have := hfar _ (P.mem_sites.mpr ⟨a, P.mem_closedTail ha, rfl⟩)
    rw [dist_self] at this
    exact (not_lt_of_ge (mul_nonneg ε_pos.le hR.le) this).elim
  · change P.walk t = _ at heq
    rw [heq] at hfar hnear
    have ha := P.mem_closedTail (mem_walkEdges he).1
    have hb := P.mem_closedTail (mem_walkEdges he).2
    have h₀ := distanceEdge_lipschitz S e.1 e.2 u 0
    have h₁ := distanceEdge_lipschitz S e.1 e.2 u (dist e.1 e.2)
    rw [distanceEdge_left, sub_zero, abs_of_nonneg hu.1] at h₀
    rw [distanceEdge_right, abs_of_nonpos (sub_nonpos.mpr hu.2)] at h₁
    have hu₀ := (hfar _ (P.mem_sites.mpr ⟨e.1, ha, rfl⟩)).trans_le h₀
    have hu₁ := (hfar _ (P.mem_sites.mpr ⟨e.2, hb, rfl⟩)).trans_le h₁
    refine ⟨e, he, by linarith, ?_⟩
    rw [dist_comm, distanceVertex_edge S hx hu, min_le_iff] at hnear
    rcases hnear with h | h
    · refine ⟨true, ?_⟩
      rw [ite_eq_left rfl, distanceVertex_eq S hx]
      linarith [hu.1]
    · refine ⟨false, ?_⟩
      rw [ite_eq_right Bool.false_ne_true, distanceVertex_eq S hx]
      linarith [hu.2]

private theorem walkEdges_set_weight (a : α) (l : List α) [DecidableEq α] :
    ∑ e ∈ (walkEdges a l).toFinset, dist e.1 e.2 ≤ pathFrom a l := by
  induction l generalizing a with
  | nil => simp [walkEdges, pathFrom]
  | cons b l ih =>
    simp only [walkEdges, List.toFinset_cons, pathFrom]
    by_cases h : (a, b) ∈ (walkEdges b l).toFinset
    · rw [Finset.insert_eq_of_mem h]
      exact (ih b).trans (by linarith [dist_nonneg (x := a) (y := b)])
    · rw [sum_insert h]
      exact add_le_add (le_refl _) (ih b)

theorem empty_stretch_weight (J : Finset ℤ) (Z : ℤ → Finset (S → ℝ))
    (hZ : ∀ j ∈ J, Z j ⊆ P.sites)
    (hsep : ∀ j ∈ J, (↑(Z j) : Set (S → ℝ)).Pairwise fun x y => 4096 * scale j < dist x y)
    (hbad : ∀ j ∈ J, ∀ z ∈ Z j, ¬ P.DenseAt z (scale j)) :
    ∑ j ∈ J, scale j * (Z j).card ≤ (3 / ε) * P.length := by
  classical
  let E := (walkEdges P.first P.closedTail).toFinset
  let active := fun j : ℤ => E.filter (fun e => 2 * ε * scale j < dist e.1 e.2)
  have hcard (j : ℤ) (hj : j ∈ J) : (Z j).card ≤ (active j).card * 2 := by
    have ha (z : Z j) : ∃ e ∈ active j, ∃ side : Bool,
        dist (↑z : S → ℝ) (distanceVertex S (if side then e.1 else e.2)) ≤ 256 * scale j := by
      obtain ⟨e, he, hlen, side, hdist⟩ :=
        P.long_edge_of_not_dense (hZ j hj z.2) (scale_pos j) (hbad j hj z z.2)
      exact ⟨e, mem_filter.mpr ⟨List.mem_toFinset.mpr he, hlen⟩, side, hdist⟩
    choose e he b hb using ha
    let dest : Z j → (active j) × Bool := fun z => (⟨e z, he z⟩, b z)
    have hinj : Function.Injective dest := by
      intro z w hd
      have heq : e z = e w := congrArg (fun p : (active j) × Bool => (p.1 : α × α)) hd
      have hbq : b z = b w := congrArg Prod.snd hd
      have hz := hb z
      have hw := hb w
      rw [← heq, ← hbq] at hw
      let p := distanceVertex S (if b z then (e z).1 else (e z).2)
      have ht := dist_triangle (↑z : S → ℝ) p (↑w : S → ℝ)
      rw [dist_comm p (↑w : S → ℝ)] at ht
      by_contra hne
      exact (not_le_of_gt (hsep j hj z.2 w.2 (fun hh => hne (Subtype.ext hh))))
        (by change dist (↑z : S → ℝ) p ≤ _ at hz
            change dist (↑w : S → ℝ) p ≤ _ at hw
            linarith [scale_pos j])
    simpa using Fintype.card_le_of_injective dest hinj
  have hsum : ∑ j ∈ J, scale j * (Z j).card ≤
      2 * ∑ e ∈ E, ∑ j ∈ J.filter (fun j => 2 * ε * scale j < dist e.1 e.2), scale j := by
    calc
      _ ≤ ∑ j ∈ J, 2 * ((active j).card * scale j) := by
        refine sum_le_sum fun j hj => ?_
        have hle : ((Z j).card : ℝ) ≤ ((active j).card : ℝ) * 2 := by exact_mod_cast hcard j hj
        nlinarith only [mul_le_mul_of_nonneg_left hle (scale_pos j).le]
      _ = 2 * ∑ j ∈ J, ∑ e ∈ active j, scale j := by simp [mul_sum, nsmul_eq_mul]
      _ = _ := by simp only [active, sum_filter]; rw [sum_comm]
  have hε : 0 < 2 * ε := by linarith [ε_pos]
  have he (e : α × α) : ∑ j ∈ J.filter (fun j => 2 * ε * scale j < dist e.1 e.2), scale j ≤
      3 * (dist e.1 e.2 / (2 * ε)) := by
    refine sum_scale_below _ (div_nonneg dist_nonneg hε.le) fun j hj => ?_
    exact (lt_div_iff₀ hε).mpr (by simpa only [mul_comm (scale j)] using (mem_filter.mp hj).2)
  have hE := walkEdges_set_weight P.first P.closedTail
  have htotal : 2 * (∑ e ∈ E, 3 * (dist e.1 e.2 / (2 * ε))) ≤ (3 / ε) * P.length := by
    have hh : ∑ e ∈ E, 3 * (dist e.1 e.2 / (2 * ε)) =
        (3 / (2 * ε)) * ∑ e ∈ E, dist e.1 e.2 := by
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    rw [hh]
    have hcoef : 2 * (3 / (2 * ε)) = 3 / ε := by field_simp [ε_pos.ne']
    rw [← mul_assoc, hcoef]
    exact mul_le_mul_of_nonneg_left hE (div_nonneg (by norm_num) ε_pos.le)
  exact hsum.trans ((mul_le_mul_of_nonneg_left (sum_le_sum (fun e _ => he e)) (by norm_num)).trans htotal)

theorem nonregular_separated_weight (J : Finset ℤ) (Z : ℤ → Finset (S → ℝ))
    (hJ : ∀ j ∈ J, scale j ≤ P.length) (hZ : ∀ j ∈ J, Z j ⊆ P.sites)
    (hsep : ∀ j ∈ J, (↑(Z j) : Set (S → ℝ)).Pairwise fun x y => 4096 * scale j < dist x y)
    (hn : ∀ j ∈ J, ∀ z ∈ Z j, ¬ P.Regular z (scale j)) :
    ∑ j ∈ J, scale j * (Z j).card ≤ (3 + 18903 / ε) * P.length := by
  classical
  let A := fun j : ℤ => (Z j).filter (fun z => dist z (P.walk 0) ≤ 1024 * scale j)
  let far := fun j : ℤ => (Z j).filter (fun z => 1024 * scale j < dist z (P.walk 0))
  let bends := fun j => (far j).filter fun z =>
    ¬ BallDefectBound P.walk P.length z (1024 * scale j) (ε * scale j / 100)
  let gaps := fun j => (far j).filter fun z =>
    BallDefectBound P.walk P.length z (1024 * scale j) (ε * scale j / 100) ∧
      ¬ ∃ f, ChartOn f (tourBall P.walk P.length z (256 * scale j)) (ε * scale j)
  let empty := fun j => (Z j).filter fun z => ¬ P.DenseAt z (scale j)
  have hγ a (_ : a ∈ Icc (0 : ℝ) P.length) b (_ : b ∈ Icc (0 : ℝ) P.length) :=
    P.distance_le_time a b
  have hA := near_start_weight P.length_nonneg J A hJ
    (fun j hj => (hsep j hj).mono (filter_subset _ _))
    (fun j _ z hz => (mem_filter.mp hz).2)
  have hB := bend_weight P.length_nonneg hγ J bends
    (fun j hj => (hsep j hj).mono ((filter_subset _ _).trans (filter_subset _ _)))
    (fun j _ z hz => by rw [← P.closed]; exact (mem_filter.mp (mem_filter.mp hz).1).2)
    (fun j _ z hz => (mem_filter.mp hz).2)
  have hC := chart_failure_weight P.continuous P.length_nonneg P.closed hγ J gaps
    (fun j hj => (hsep j hj).mono ((filter_subset _ _).trans (filter_subset _ _)))
    (fun j hj z hz => P.sites_in_walk (hZ j hj (mem_filter.mp (mem_filter.mp hz).1).1))
    (fun j _ z hz => (mem_filter.mp (mem_filter.mp hz).1).2)
    (fun j _ z hz => (mem_filter.mp hz).2.1)
    (fun j _ z hz => (mem_filter.mp hz).2.2)
  have hE := P.empty_stretch_weight J empty
    (fun j hj => (filter_subset _ _).trans (hZ j hj))
    (fun j hj => (hsep j hj).mono (filter_subset _ _))
    (fun j _ z hz => (mem_filter.mp hz).2)
  have hcard (j : ℤ) (hj : j ∈ J) :
      (Z j).card ≤ (A j).card + (bends j).card + (gaps j).card + (empty j).card := by
    have hsub : Z j ⊆ A j ∪ bends j ∪ gaps j ∪ empty j := by
      intro z hz
      by_cases ha : dist z (P.walk 0) ≤ 1024 * scale j
      · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl
          (mem_union.mpr (Or.inl (mem_filter.mpr ⟨hz, ha⟩))))))
      · have hfar : z ∈ far j := mem_filter.mpr ⟨hz, lt_of_not_ge ha⟩
        by_cases hb : BallDefectBound P.walk P.length z (1024 * scale j) (ε * scale j / 100)
        · by_cases hc : ∃ f, ChartOn f (tourBall P.walk P.length z (256 * scale j)) (ε * scale j)
          · exact mem_union.mpr (Or.inr (mem_filter.mpr
              ⟨hz, fun hd => hn j hj z hz (P.regular_of_conditions (lt_of_not_ge ha) hb hc hd)⟩))
          · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inr (mem_filter.mpr ⟨hfar, hb, hc⟩))))
        · exact mem_union.mpr (Or.inl (mem_union.mpr
            (Or.inl (mem_union.mpr (Or.inr (mem_filter.mpr ⟨hfar, hb⟩))))))
    have h₀ := Finset.card_le_card hsub
    have h₁ := card_union_le (A j ∪ bends j ∪ gaps j) (empty j)
    have h₂ := card_union_le (A j ∪ bends j) (gaps j)
    have h₃ := card_union_le (A j) (bends j)
    omega
  have hsum : ∑ j ∈ J, scale j * (Z j).card ≤
      ∑ j ∈ J, (scale j * (A j).card + scale j * (bends j).card +
        scale j * (gaps j).card + scale j * (empty j).card) := by
    refine sum_le_sum fun j hj => ?_
    have hc : ((Z j).card : ℝ) ≤ (A j).card + (bends j).card + (gaps j).card + (empty j).card := by
      exact_mod_cast hcard j hj
    simpa only [mul_add] using mul_le_mul_of_nonneg_left hc (scale_pos j).le
  simp only [sum_add_distrib] at hsum
  norm_num [ε] at hB hC hE ⊢
  linarith

end OfflineTour

theorem exists_separated_net (T : Finset α) {r : ℝ} (hr : 0 ≤ r) :
    ∃ Z ⊆ T, (↑Z : Set α).Pairwise (fun x y => r < dist x y) ∧
      ∀ x ∈ T, ∃ z ∈ Z, dist z x ≤ r := by
  classical
  let F := T.powerset.filter fun Z : Finset α => (↑Z : Set α).Pairwise (fun x y => r < dist x y)
  have hF : F.Nonempty := ⟨∅, by simp [F, Set.pairwise_empty]⟩
  obtain ⟨Z, hZ, hmax⟩ := exists_max_image F card hF
  obtain ⟨hsub, hsep⟩ := mem_filter.mp hZ
  refine ⟨Z, mem_powerset.mp hsub, hsep, ?_⟩
  intro x hx
  by_contra! h
  have hxZ : x ∉ Z := fun he => (not_lt_of_ge hr) (by simpa using h x he)
  have hs : (↑(insert x Z) : Set α).Pairwise (fun u v => r < dist u v) := by
    rw [coe_insert, Set.pairwise_insert]
    exact ⟨hsep, fun y hy _ => ⟨by rw [dist_comm]; exact h y hy, h y hy⟩⟩
  have hc := hmax (insert x Z) (mem_filter.mpr
    ⟨mem_powerset.mpr (insert_subset hx (mem_powerset.mp hsub)), hs⟩)
  rw [card_insert_of_notMem hxZ] at hc
  omega

end DeterministicInsertion
