module

public import DeterministicInsertion.Passages
public import DeterministicInsertion.Prices
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Diameter-covering prices

A piece pays an upper bound on its diameter. Taking the infimum over these bounds gives
the same price as taking the infimum over the actual diameters; upper bounds let us
construct a replacement cover directly.
-/

@[expose] public section

open Set MeasureTheory
open scoped BigOperators

namespace DeterministicInsertion

variable {α : Type*} [PseudoMetricSpace α]

structure CoverPiece (α : Type*) where
  points : Set α
  cost : ℝ

def CoverPiece.Bounded (c : CoverPiece α) : Prop :=
  0 ≤ c.cost ∧ ∀ x ∈ c.points, ∀ y ∈ c.points, dist x y ≤ c.cost

def Covers (S : Set α) (s : ℝ) (C : Finset (CoverPiece α)) : Prop :=
  (∀ x ∈ S, ∃ c ∈ C, x ∈ c.points) ∧ ∀ c ∈ C, c.Bounded ∧ c.cost ≤ s

noncomputable def coverCosts (S : Set α) (s : ℝ) : Set ℝ :=
  {w | ∃ C : Finset (CoverPiece α), Covers S s C ∧ ∑ c ∈ C, c.cost = w}

noncomputable def coverPrice (S : Set α) (s : ℝ) : ℝ :=
  sInf (coverCosts S s)

theorem coverCosts_bddBelow (S : Set α) (s : ℝ) : BddBelow (coverCosts S s) := by
  refine ⟨0, ?_⟩
  rintro w ⟨C, hC, rfl⟩
  exact Finset.sum_nonneg fun c hc => (hC.2 c hc).1.1

theorem Covers.price_le {S : Set α} {s : ℝ} {C : Finset (CoverPiece α)} (h : Covers S s C) :
    coverPrice S s ≤ ∑ c ∈ C, c.cost :=
  csInf_le (coverCosts_bddBelow S s) ⟨C, h, rfl⟩

theorem coverPrice_nonneg {S : Set α} {s : ℝ} (h : (coverCosts S s).Nonempty) :
    0 ≤ coverPrice S s := by
  refine le_csInf h ?_
  rintro w ⟨C, hC, rfl⟩
  exact Finset.sum_nonneg fun c hc => (hC.2 c hc).1.1

theorem coverPrice_antitone {S : Set α} {s t : ℝ} (hle : s ≤ t)
    (hn : (coverCosts S s).Nonempty) : coverPrice S t ≤ coverPrice S s := by
  refine le_csInf hn ?_
  rintro w ⟨C, hC, rfl⟩
  exact Covers.price_le ⟨hC.1, fun p hp => ⟨(hC.2 p hp).1, (hC.2 p hp).2.trans hle⟩⟩

private theorem interval_in_mesh {step : ℝ} {t : ℝ} (ht : 0 ≤ t) (n : ℕ)
    (hn : 0 < n) (hu : t ≤ (n : ℝ) * step) :
    ∃ i < n, t ∈ Icc ((i : ℝ) * step) ((i + 1 : ℝ) * step) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : 0 < n ∧ t ≤ (n : ℝ) * step
    · obtain ⟨i, hi, hti⟩ := ih h.1 h.2
      exact ⟨i, Nat.lt_succ_of_lt hi, hti⟩
    · refine ⟨n, Nat.lt_succ_self n, ?_, by exact_mod_cast hu⟩
      rcases n.eq_zero_or_pos with rfl | hn
      · simpa using ht
      · exact le_of_not_ge (fun hh => h ⟨hn, hh⟩)

theorem walk_has_cheap_cover (γ : ℝ → α) {L s : ℝ} (hL : 0 ≤ L) (hs : 0 < s)
    (hγ : ∀ a ∈ Icc (0 : ℝ) L, ∀ b ∈ Icc (0 : ℝ) L, dist (γ a) (γ b) ≤ |a - b|) :
    ∃ C : Finset (CoverPiece α), Covers (γ '' Icc 0 L) s C ∧ ∑ c ∈ C, c.cost ≤ L := by
  classical
  obtain ⟨n, hn⟩ := exists_nat_gt (L / s)
  have hnR : (0 : ℝ) < n := (div_nonneg hL hs.le).trans_lt hn
  let step := L / n
  have hstep : 0 ≤ step := div_nonneg hL hnR.le
  have hst : step ≤ s := (div_le_iff₀ hnR).mpr (by
    have := (div_lt_iff₀ hs).mp hn
    linarith only [this, mul_comm (n : ℝ) s])
  have hmesh : (n : ℝ) * step = L := by dsimp [step]; field_simp
  let piece := fun i : ℕ =>
    (⟨γ '' Icc ((i : ℝ) * step) ((i + 1 : ℝ) * step), step⟩ : CoverPiece α)
  let C := (Finset.range n).image piece
  refine ⟨C, ⟨?_, ?_⟩, ?_⟩
  · rintro x ⟨t, ht, rfl⟩
    obtain ⟨i, hin, hi⟩ := interval_in_mesh ht.1 n (by exact_mod_cast hnR)
      (by rw [hmesh]; exact ht.2)
    exact ⟨piece i, Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hin, rfl⟩, t, hi, rfl⟩
  · intro c hc
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hc
    have hin : (i : ℝ) + 1 ≤ n := by exact_mod_cast (Finset.mem_range.mp hi)
    have hsub : Icc ((i : ℝ) * step) ((i + 1 : ℝ) * step) ⊆ Icc 0 L :=
      Icc_subset_Icc (mul_nonneg (Nat.cast_nonneg _) hstep)
        ((mul_le_mul_of_nonneg_right hin hstep).trans_eq hmesh)
    refine ⟨⟨hstep, ?_⟩, hst⟩
    rintro x ⟨a, ha, rfl⟩ y ⟨b, hb, rfl⟩
    exact (hγ a (hsub ha) b (hsub hb)).trans
      (abs_le.mpr ⟨by linarith [ha.1, hb.2], by linarith [ha.2, hb.1]⟩)
  · calc
      ∑ c ∈ C, c.cost ≤ ∑ i ∈ Finset.range n, (piece i).cost :=
        Finset.sum_image_le_of_nonneg fun c hc => by
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hc
          exact hstep
      _ = L := by simpa [piece] using hmesh

theorem walk_coverPrices (γ : ℝ → α) {L : ℝ} (hL : 0 ≤ L)
    (hγ : ∀ a ∈ Icc (0 : ℝ) L, ∀ b ∈ Icc (0 : ℝ) L, dist (γ a) (γ b) ≤ |a - b|) :
    (∀ s > 0, (coverCosts (γ '' Icc 0 L) s).Nonempty) ∧
      (∀ s > 0, 0 ≤ coverPrice (γ '' Icc 0 L) s ∧ coverPrice (γ '' Icc 0 L) s ≤ L) ∧
      AntitoneOn (coverPrice (γ '' Icc 0 L)) (Ioi 0) := by
  have hne (s : ℝ) (hs : 0 < s) : (coverCosts (γ '' Icc 0 L) s).Nonempty := by
    obtain ⟨C, hC, _⟩ := walk_has_cheap_cover γ hL hs hγ
    exact ⟨_, C, hC, rfl⟩
  refine ⟨hne, ?_, ?_⟩
  · intro s hs
    obtain ⟨C, hC, hc⟩ := walk_has_cheap_cover γ hL hs hγ
    exact ⟨coverPrice_nonneg (hne s hs), hC.price_le.trans hc⟩
  · intro a ha b _ hab
    exact coverPrice_antitone hab (hne a ha)

private def projection (a : α) (c : CoverPiece α) : Set ℝ := dist a '' c.points

private theorem projection_bounds (a : α) {c : CoverPiece α} (hc : c.Bounded) :
    BddBelow (projection a c) ∧ BddAbove (projection a c) ∧
      sSup (projection a c) - sInf (projection a c) ≤ c.cost := by
  have hbelow : BddBelow (projection a c) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨x, _, rfl⟩
    exact dist_nonneg
  refine ⟨hbelow, ?_⟩
  rcases (projection a c).eq_empty_or_nonempty with h | h
  · simp [h, Real.sSup_empty, Real.sInf_empty, hc.1]
  obtain ⟨_, y, hy, rfl⟩ := h
  have hdist {u v : ℝ} (hu : u ∈ projection a c) (hv : v ∈ projection a c) :
      u - c.cost ≤ v := by
    obtain ⟨x, hx, rfl⟩ := hu
    obtain ⟨y, hy, rfl⟩ := hv
    have h₀ := dist_triangle a y x
    have h₁ := hc.2 y hy x hx
    linarith
  have habove : BddAbove (projection a c) :=
    ⟨dist a y + c.cost, fun _ hx => sub_le_iff_le_add.mp (hdist hx ⟨y, hy, rfl⟩)⟩
  have hne : (projection a c).Nonempty := ⟨_, y, hy, rfl⟩
  refine ⟨habove, sub_le_iff_le_add.mpr (csSup_le hne ?_)⟩
  intro u hu
  have hl := le_csInf hne fun v hv => hdist hu hv
  linarith

/-- Every finite family covering a passage pays at least the distance between its endpoints. -/
theorem cover_passage_cost {γ : ℝ → α} {a b s : ℝ} (hab : a ≤ b)
    (hγ : ContinuousOn γ (Icc a b)) {C : Finset (CoverPiece α)}
    (hC : Covers (γ '' Icc a b) s C) :
    dist (γ a) (γ b) ≤ ∑ c ∈ C, c.cost := by
  let proj := projection (γ a)
  let interval := fun c => Icc (sInf (proj c)) (sSup (proj c))
  have hsub : Icc 0 (dist (γ a) (γ b)) ⊆ ⋃ c ∈ C, interval c := by
    intro r hr
    have hf : ContinuousOn (fun t => dist (γ a) (γ t)) (Icc a b) :=
      ((continuous_const : Continuous (fun _ : α => γ a)).dist continuous_id).comp_continuousOn hγ
    have hin : r ∈ Icc (dist (γ a) (γ a)) (dist (γ a) (γ b)) := by simpa using hr
    obtain ⟨t, ht, he⟩ := intermediate_value_Icc hab hf hin
    obtain ⟨c, hc, htc⟩ := hC.1 (γ t) ⟨t, ht, rfl⟩
    have hproject : r ∈ proj c := ⟨γ t, htc, he⟩
    have hbd := projection_bounds (γ a) (hC.2 c hc).1
    exact mem_iUnion₂.mpr ⟨c, hc, csInf_le hbd.1 hproject, le_csSup hbd.2.1 hproject⟩
  have hsum : 0 ≤ ∑ c ∈ C, c.cost := Finset.sum_nonneg fun c hc => (hC.2 c hc).1.1
  apply (ENNReal.ofReal_le_ofReal_iff hsum).mp
  calc
    ENNReal.ofReal (dist (γ a) (γ b)) = volume (Icc 0 (dist (γ a) (γ b))) := by
      rw [Real.volume_Icc, sub_zero]
    _ ≤ volume (⋃ c ∈ C, interval c) := measure_mono hsub
    _ ≤ ∑ c ∈ C, volume (interval c) := measure_biUnion_finset_le _ _
    _ ≤ ENNReal.ofReal (∑ c ∈ C, c.cost) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun c hc => (hC.2 c hc).1.1)]
      exact Finset.sum_le_sum fun c hc => by
        rw [show interval c = Icc (sInf (proj c)) (sSup (proj c)) from rfl, Real.volume_Icc]
        exact ENNReal.ofReal_le_ofReal (projection_bounds (γ a) (hC.2 c hc).1).2.2

theorem coverPrice_le_replacing {ι : Type*} {S : Set α} {s r b : ℝ}
    {C U : Finset (CoverPiece α)} (hC : Covers S s C) (hU : U ⊆ C)
    (Y : Finset ι) (center : ι → α) (hr : 0 ≤ r) (hs : s ≤ b) (hb : 2 * r ≤ b)
    (h : ∀ c ∈ U, ∃ i ∈ Y, c.points ⊆ Metric.closedBall (center i) r) :
    coverPrice S b ≤ (∑ c ∈ C, c.cost) - (∑ c ∈ U, c.cost) + 2 * r * Y.card := by
  classical
  let ball := fun i => (⟨Metric.closedBall (center i) r, 2 * r⟩ : CoverPiece α)
  let V := Y.image ball
  let D := (C \ U) ∪ V
  have hV {c : CoverPiece α} (hc : c ∈ V) : c.Bounded ∧ c.cost ≤ b := by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hc
    refine ⟨⟨by positivity, ?_⟩, hb⟩
    intro x hx y hy
    have h₁ : dist x (center i) ≤ r := hx
    have h₂ : dist y (center i) ≤ r := hy
    have ht := dist_triangle x (center i) y
    rw [dist_comm (center i) y] at ht
    change dist x y ≤ 2 * r
    linarith
  have hD : Covers S b D := by
    constructor
    · intro x hx
      obtain ⟨c, hc, hxc⟩ := hC.1 x hx
      by_cases hcu : c ∈ U
      · obtain ⟨i, hi, hci⟩ := h c hcu
        exact ⟨ball i, Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨i, hi, rfl⟩)), hci hxc⟩
      · exact ⟨c, Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨hc, hcu⟩)), hxc⟩
    · intro c hc
      rcases Finset.mem_union.mp hc with hm | hm
      · have := hC.2 c (Finset.mem_sdiff.mp hm).1
        exact ⟨this.1, this.2.trans hs⟩
      · exact hV hm
  have hsum : ∑ c ∈ D, c.cost ≤ (∑ c ∈ C \ U, c.cost) + (∑ c ∈ V, c.cost) := by
    have hsplit := Finset.sum_union_inter (s₁ := C \ U) (s₂ := V) (f := CoverPiece.cost)
    have hpos : 0 ≤ ∑ c ∈ (C \ U) ∩ V, c.cost :=
      Finset.sum_nonneg fun _ hc => (hV (Finset.mem_inter.mp hc).2).1.1
    change ∑ c ∈ (C \ U) ∪ V, c.cost ≤ _
    linarith
  have hball : ∑ c ∈ V, c.cost ≤ 2 * r * Y.card := by
    have hle := Finset.sum_image_le_of_nonneg (s := Y) (g := ball)
      (f := CoverPiece.cost) (fun _ hc => (hV hc).1.1)
    simpa [ball, mul_comm (2 * r) (Y.card : ℝ)] using hle
  have hsplit := Finset.sum_sdiff (f := CoverPiece.cost) hU
  exact hD.price_le.trans (by linarith)

end DeterministicInsertion
