module

public import DeterministicInsertion.Charts
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Straight passages

The chart need not be continuous. To find a visit, apply the intermediate value theorem
to the distance from the entry point of the passage, not to the chart coordinate.
-/

@[expose] public section

open Set

namespace DeterministicInsertion

variable {α : Type*} [PseudoMetricSpace α]

def DefectOn (γ : ℝ → α) (a b δ : ℝ) : Prop :=
  ∀ ⦃u v w⦄, a ≤ u → u ≤ v → v ≤ w → w ≤ b → defect (γ u) (γ v) (γ w) ≤ δ

structure BallPassage (γ : ℝ → α) (p : α) (R a b : ℝ) : Prop where
  ordered : a ≤ b
  left_eq : dist p (γ a) = R
  right_eq : dist p (γ b) = R
  inside : ∀ ⦃u⦄, u ∈ Icc a b → dist p (γ u) ≤ R

theorem exists_ballPassage {γ : ℝ → α} (hγ : Continuous γ)
    {p : α} {R l m u : ℝ} (hl : l ≤ m) (hu : m ≤ u)
    (hleft : R ≤ dist p (γ l)) (hright : R ≤ dist p (γ u)) (hm : dist p (γ m) < R) :
    ∃ a b, l ≤ a ∧ a ≤ m ∧ m ≤ b ∧ b ≤ u ∧ BallPassage γ p R a b := by
  let d := fun t => dist p (γ t)
  have hd : Continuous d := continuous_const.dist hγ
  let A := Icc l m ∩ d ⁻¹' {R}
  let B := Icc m u ∩ d ⁻¹' {R}
  have hclosed : IsClosed (d ⁻¹' {R}) := isClosed_singleton.preimage hd
  have hA : A.Nonempty := by
    obtain ⟨a, ha, he⟩ := intermediate_value_Icc' hl hd.continuousOn ⟨hm.le, hleft⟩
    exact ⟨a, ha, he⟩
  have hB : B.Nonempty := by
    obtain ⟨b, hb, he⟩ := intermediate_value_Icc hu hd.continuousOn ⟨hm.le, hright⟩
    exact ⟨b, hb, he⟩
  obtain ⟨a, ha⟩ := (isCompact_Icc.inter_right hclosed : IsCompact A).exists_isGreatest hA
  obtain ⟨b, hb⟩ := (isCompact_Icc.inter_right hclosed : IsCompact B).exists_isLeast hB
  have ha₀ : a ∈ Icc l m := ha.1.1
  have hb₀ : b ∈ Icc m u := hb.1.1
  have hea : d a = R := ha.1.2
  have heb : d b = R := hb.1.2
  refine ⟨a, b, ha₀.1, ha₀.2, hb₀.1, hb₀.2, ha₀.2.trans hb₀.1, hea, heb, ?_⟩
  intro t ht
  change d t ≤ R
  by_contra! h
  rcases le_total t m with htm | hmt
  · obtain ⟨w, hw, he⟩ := intermediate_value_Icc' htm hd.continuousOn ⟨hm.le, h.le⟩
    have hwA : w ∈ A := ⟨⟨ha₀.1.trans (ht.1.trans hw.1), hw.2⟩, he⟩
    have hwa := ha.2 hwA
    have : t = a := le_antisymm (hw.1.trans hwa) ht.1
    exact (ne_of_gt h) (this.symm ▸ hea)
  · obtain ⟨w, hw, he⟩ := intermediate_value_Icc hmt hd.continuousOn ⟨hm.le, h.le⟩
    have hwB : w ∈ B := ⟨⟨hw.1, hw.2.trans (ht.2.trans hb₀.2)⟩, he⟩
    have hbw := hb.2 hwB
    have : t = b := le_antisymm ht.2 (hbw.trans hw.2)
    exact (ne_of_gt h) (this.symm ▸ heb)

theorem DefectOn.backtracking {γ : ℝ → α} {f : α → ℝ} {a b δ e : ℝ} {s : Set α}
    (hd : DefectOn γ a b δ) (hf : ChartOn f s e) (hmem : ∀ t ∈ Icc a b, γ t ∈ s)
    (hord : f (γ a) ≤ f (γ b)) {u v : ℝ} (hu : a ≤ u) (huv : u ≤ v) (hv : v ≤ b) :
    f (γ u) - f (γ v) ≤ δ + 2 * e :=
  hf.backtracking (hmem _ ⟨le_rfl, hu.trans (huv.trans hv)⟩)
    (hmem _ ⟨hu, huv.trans hv⟩) (hmem _ ⟨hu.trans huv, hv⟩)
    (hmem _ ⟨hu.trans (huv.trans hv), le_rfl⟩) hord (hd le_rfl hu (huv.trans hv) le_rfl)
    (hd hu huv hv le_rfl)

theorem DefectOn.visits_coordinate {γ : ℝ → α} {f : α → ℝ} {a b δ e : ℝ} {s : Set α}
    (hγ : ContinuousOn γ (Icc a b)) (hab : a ≤ b) (hd : DefectOn γ a b δ)
    (hf : ChartOn f s e) (hmem : ∀ t ∈ Icc a b, γ t ∈ s) (hord : f (γ a) ≤ f (γ b))
    {x : α} (hx : x ∈ s) (he : 0 ≤ e) (hδ : 0 ≤ δ)
    (hl : δ + 3 * e < f x - f (γ a)) (hr : e ≤ f (γ b) - f x) :
    ∃ u ∈ Icc a b, dist (γ u) x ≤ 2 * e := by
  have ha := hmem a (left_mem_Icc.mpr hab)
  have hb := hmem b (right_mem_Icc.mpr hab)
  have h₀ := (hf.bounds ha hb).1
  rw [abs_of_nonpos (sub_nonpos.mpr hord)] at h₀
  let d := fun t => dist (γ a) (γ t)
  have hcont : ContinuousOn d (Icc a b) :=
    ((continuous_const : Continuous (fun _ : α => γ a)).dist continuous_id).comp_continuousOn hγ
  have hin : f x - f (γ a) ∈ Icc (d a) (d b) := by
    constructor
    · change dist (γ a) (γ a) ≤ _
      rw [dist_self]
      linarith
    · change _ ≤ dist (γ a) (γ b)
      linarith
  obtain ⟨u, hu, heq⟩ := intermediate_value_Icc hab hcont hin
  have huv := hf.bounds ha (hmem u hu)
  change dist (γ a) (γ u) = _ at heq
  rw [heq] at huv
  have hforward : f (γ a) ≤ f (γ u) := by
    by_contra! hn
    rw [abs_of_nonneg (sub_nonneg.mpr hn.le)] at huv
    have hback := hd.backtracking hf hmem hord le_rfl hu.1 hu.2
    linarith [huv.2]
  rw [abs_of_nonpos (sub_nonpos.mpr hforward)] at huv
  refine ⟨u, hu, (hf.bounds (hmem u hu) hx).2.trans ?_⟩
  have ha' : |f (γ u) - f x| ≤ e :=
    abs_le.mpr ⟨by linarith [huv.2], by linarith [huv.1]⟩
  linarith

theorem DefectOn.visits_in_order {γ : ℝ → α} {f : α → ℝ} {a b δ e : ℝ} {s : Set α}
    (hd : DefectOn γ a b δ) (hf : ChartOn f s e) (hmem : ∀ t ∈ Icc a b, γ t ∈ s)
    (hord : f (γ a) ≤ f (γ b)) {u v : ℝ} (hu : u ∈ Icc a b) (hv : v ∈ Icc a b)
    {x y : α} (hx : x ∈ s) (hy : y ∈ s)
    (hux : dist (γ u) x ≤ 4 * e) (hvy : dist (γ v) y ≤ 4 * e)
    (hgap : δ + 12 * e < f y - f x) : u < v := by
  by_contra! h
  have hback := hd.backtracking hf hmem hord hv.1 h hu.2
  have h₀ := (hf.bounds (hmem u hu) hx).1
  have h₁ := (hf.bounds (hmem v hv) hy).1
  linarith [le_abs_self (f (γ u) - f x), neg_abs_le (f (γ v) - f y)]

theorem BallPassage.endpoint_coordinates {γ : ℝ → α} {p : α} {h a b e δ : ℝ}
    (hpass : BallPassage γ p (8 * h) a b) {f : α → ℝ} {s : Set α}
    (hf : ChartOn f s e) (hmem : ∀ t ∈ Icc a b, γ t ∈ s)
    (hp : p ∈ s) (hf₀ : f p = 0) (hd : DefectOn γ a b δ) (hord : f (γ a) ≤ f (γ b))
    {m : ℝ} (hm : m ∈ Icc a b) (hnear : dist p (γ m) ≤ 2 * h)
    (hsmall : δ + 3 * e < 12 * h) :
    f (γ a) ≤ -(8 * h) + e ∧ 8 * h - e ≤ f (γ b) := by
  have ha := hmem a (left_mem_Icc.mpr hpass.ordered)
  have hb := hmem b (right_mem_Icc.mpr hpass.ordered)
  have hpa := hf.bounds hp ha
  have hpb := hf.bounds hp hb
  rw [hf₀, zero_sub, abs_neg, hpass.left_eq] at hpa
  rw [hf₀, zero_sub, abs_neg, hpass.right_eq] at hpb
  have hab := (hf.bounds ha hb).2
  rw [abs_of_nonpos (sub_nonpos.mpr hord)] at hab
  have htri₁ := dist_triangle p (γ m) (γ a)
  have htri₂ := dist_triangle p (γ m) (γ b)
  rw [hpass.left_eq, dist_comm (γ m) (γ a)] at htri₁
  rw [hpass.right_eq] at htri₂
  have hdef := hd le_rfl hm.1 hm.2 le_rfl
  unfold defect at hdef
  have ha' : f (γ a) < 0 := by
    by_contra! hn
    rw [abs_of_nonneg hn] at hpa
    rw [abs_of_nonneg (hn.trans hord)] at hpb
    linarith [hpa.2, hpb.1]
  have hb' : 0 < f (γ b) := by
    by_contra! hn
    rw [abs_of_nonpos (hord.trans hn)] at hpa
    rw [abs_of_nonpos hn] at hpb
    linarith [hpa.1, hpb.2]
  rw [abs_of_nonpos ha'.le] at hpa
  rw [abs_of_nonneg hb'.le] at hpb
  constructor <;> linarith [hpa.2, hpb.2]

theorem BallPassage.visits_inner_ball {γ : ℝ → α} {p : α} {h a b e δ : ℝ}
    (hpass : BallPassage γ p (8 * h) a b) {f : α → ℝ} {s : Set α}
    (hγ : ContinuousOn γ (Icc a b)) (hf : ChartOn f s e) (hmem : ∀ t ∈ Icc a b, γ t ∈ s)
    (hp : p ∈ s) (hf₀ : f p = 0) (hd : DefectOn γ a b δ) (hord : f (γ a) ≤ f (γ b))
    {m : ℝ} (hm : m ∈ Icc a b) (hnear : dist p (γ m) ≤ 2 * h)
    (he : 0 ≤ e) (hδ : 0 ≤ δ) (hsmall : δ + 5 * e < 6 * h)
    {x : α} (hx : x ∈ s) (hpx : dist p x ≤ 2 * h) :
    ∃ u ∈ Icc a b, dist (γ u) x ≤ 2 * e := by
  have hend := hpass.endpoint_coordinates hf hmem hp hf₀ hd hord hm hnear (by linarith)
  have hx' := (hf.bounds hp hx).1
  rw [hf₀, zero_sub, abs_neg] at hx'
  exact hd.visits_coordinate hγ hpass.ordered hf hmem hord hx he hδ
    (by linarith [hend.1, neg_abs_le (f x)]) (by linarith [hend.2, le_abs_self (f x)])

noncomputable def ε : ℝ := 1 / 100000000

theorem ε_pos : 0 < ε := by norm_num [ε]

theorem BallPassage.matched_step {γ : ℝ → α} (hγ : Continuous γ)
    {p : α} {h a b m : ℝ} (hh : 0 < h) {f g : α → ℝ} {s t : Set α}
    (hpass : BallPassage γ p (8 * h) a b) (hm : m ∈ Icc a b) (hnear : dist p (γ m) ≤ 2 * h)
    (hf : ChartOn f s (ε * h)) (hp : p ∈ s) (h₀ : f p = 0)
    (hmem : ∀ u ∈ Icc a b, γ u ∈ s)
    (hmem' : ∀ u ∈ Icc a b, dist p (γ u) ≤ 8 * ((2 / 3) * h) → γ u ∈ t)
    (hmatch : ∀ ⦃x y⦄, x ∈ s ∩ t → y ∈ s ∩ t → 30 * (ε * h) < dist x y →
      (f x < f y ↔ g x < g y))
    (hd : DefectOn γ a b (ε * h / 100)) (hord : f (γ a) ≤ f (γ b)) :
    ∃ a' b' m', a ≤ a' ∧ b' ≤ b ∧ m' ∈ Icc a' b' ∧
      BallPassage γ p (8 * ((2 / 3) * h)) a' b' ∧
      dist p (γ m') ≤ 2 * ((2 / 3) * h) ∧ g (γ a') < g (γ b') := by
  have he : 0 ≤ ε * h := mul_nonneg ε_pos.le hh.le
  have heq : ε * h = h / 100000000 := by unfold ε; ring
  obtain ⟨m', hm', hvisit⟩ := hpass.visits_inner_ball hγ.continuousOn hf hmem hp h₀
    hd hord hm hnear he (by positivity) (by linarith) hp (by simpa using hh.le)
  rw [dist_comm] at hvisit
  have hl := hpass.left_eq
  have hr := hpass.right_eq
  obtain ⟨a', b', ha, ham, hmb, hb, hpass'⟩ :=
    exists_ballPassage hγ (p := p) (R := 8 * ((2 / 3) * h)) hm'.1 hm'.2
      (by linarith) (by linarith) (by linarith)
  have haI : a' ∈ Icc a b := ⟨ha, ham.trans hm'.2⟩
  have hbI : b' ∈ Icc a b := ⟨hm'.1.trans hmb, hb⟩
  have hsep : 30 * (ε * h) < dist (γ a') (γ b') := by
    have h₁ := dist_triangle p (γ m') (γ a')
    have h₂ := dist_triangle p (γ m') (γ b')
    rw [hpass'.left_eq, dist_comm (γ m') (γ a')] at h₁
    rw [hpass'.right_eq] at h₂
    have h₃ := hd ha ham hmb hb
    unfold defect at h₃
    linarith
  have horder : f (γ a') < f (γ b') := by
    by_contra! h
    have hback := hd.backtracking hf hmem hord ha hpass'.ordered hb
    have hdist := (hf.bounds (hmem a' haI) (hmem b' hbI)).2
    rw [abs_of_nonneg (sub_nonneg.mpr h)] at hdist
    linarith
  refine ⟨a', b', m', ha, hb, ⟨ham, hmb⟩, hpass', by linarith, ?_⟩
  exact (hmatch ⟨hmem _ haI, hmem' _ haI hpass'.left_eq.le⟩
    ⟨hmem _ hbI, hmem' _ hbI hpass'.right_eq.le⟩ hsep).mp horder

end DeterministicInsertion
