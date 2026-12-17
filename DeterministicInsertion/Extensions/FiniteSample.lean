module

public import DeterministicInsertion.Repeats
public import Mathlib.MeasureTheory.Measure.Hausdorff

/-! A connected metric space of finite length has a short tour through every finite sample. -/

@[expose] public section

open Set MeasureTheory
open scoped BigOperators Classical

namespace DeterministicInsertion.Extension

variable {Y : Type*} [MetricSpace Y]

section Hausdorff

variable [MeasurableSpace Y] [BorelSpace Y]

private theorem closedBall_measure_lower (hY : IsPreconnected (univ : Set Y)) {v w : Y} {r : ℝ}
    (hw : r ≤ dist w v) : ENNReal.ofReal r ≤ μH[1] (Metric.closedBall v r) := by
  let f := fun y : Y => dist y v
  have hl : LipschitzWith 1 f := LipschitzWith.dist_left v
  have hI : Icc 0 r ⊆ f '' Metric.closedBall v r := by
    intro x hx
    have hin : x ∈ Icc (f v) (f w) := ⟨by simpa [f] using hx.1, hx.2.trans hw⟩
    obtain ⟨u, _, hu⟩ := hY.intermediate_value (mem_univ v) (mem_univ w) hl.continuous.continuousOn hin
    exact ⟨u, show f u ≤ r by rw [hu]; exact hx.2, hu⟩
  calc
    ENNReal.ofReal r = μH[1] (Icc 0 r) := by rw [hausdorffMeasure_real, Real.volume_Icc, sub_zero]
    _ ≤ μH[1] (f '' Metric.closedBall v r) := measure_mono hI
    _ ≤ _ := by
      simpa using
        hl.hausdorffMeasure_image_le (by norm_num : (0 : ℝ) ≤ 1) (Metric.closedBall v r)

private theorem separated_card_length (hY : IsPreconnected (univ : Set Y))
    (hH : μH[1] (univ : Set Y) ≠ ⊤) {u : ℝ} (hu : 0 < u) (V : Finset Y)
    (hcard : 1 < V.card) (hV : (↑V : Set Y).Pairwise fun x y => u < dist x y) :
    (V.card : ℝ) * (u / 2) ≤ (μH[1] (univ : Set Y)).toReal := by
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hcard
  let B := fun v : Y => Metric.closedBall v (u / 2)
  have hlow (v : Y) (hv : v ∈ V) : ENNReal.ofReal (u / 2) ≤ μH[1] (B v) := by
    by_cases h : a = v
    · subst v
      exact closedBall_measure_lower hY (w := b) (by linarith [hV hb ha hab.symm])
    · exact closedBall_measure_lower hY (w := a) (by linarith [hV ha hv h])
  have hdis : (↑V : Set Y).PairwiseDisjoint B := by
    intro v hv w hw h
    refine Set.disjoint_left.mpr fun x hx hy => ?_
    have ht := dist_triangle v x w
    rw [dist_comm v x] at ht
    have hx' : dist x v ≤ u / 2 := hx
    have hy' : dist x w ≤ u / 2 := hy
    linarith [hV hv hw h]
  have hsum : ∑ v ∈ V, ENNReal.ofReal (u / 2) ≤ μH[1] (univ : Set Y) :=
    (Finset.sum_le_sum hlow).trans (by
      rw [← measure_biUnion_finset hdis (fun _ _ => Metric.isClosed_closedBall.measurableSet)]
      exact measure_mono (subset_univ _))
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity), Finset.sum_const, nsmul_eq_mul] at hsum
  exact (ENNReal.ofReal_le_iff_le_toReal hH).mp hsum

omit [MeasurableSpace Y] [BorelSpace Y] in
private theorem exists_sample_separation (S : Finset Y) :
    ∃ u : ℝ, 0 < u ∧ (↑S : Set Y).Pairwise fun x y => u < dist x y := by
  let E := (S ×ˢ S).filter fun z => z.1 ≠ z.2
  rcases E.eq_empty_or_nonempty with hE | hE
  · refine ⟨1, by norm_num, ?_⟩
    intro x hx y hy hn
    have h : (x,y) ∈ E := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx,hy⟩, hn⟩
    simp [hE] at h
  let W := E.image fun z => dist z.1 z.2
  have hW : W.Nonempty := hE.image _
  let d := W.min' hW
  have hp : 0 < d := by
    obtain ⟨⟨x,y⟩, hxy, he⟩ := Finset.mem_image.mp (W.min'_mem hW)
    change dist x y = d at he
    rw [← he]
    exact dist_pos.mpr (Finset.mem_filter.mp hxy).2
  refine ⟨d / 2, by positivity, ?_⟩
  intro x hx y hy hn
  have hm : dist x y ∈ W :=
    Finset.mem_image.mpr ⟨(x,y), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx,hy⟩, hn⟩, rfl⟩
  have h := W.min'_le (dist x y) hm
  linarith

private theorem max_separated_extension (hY : IsPreconnected (univ : Set Y))
    (hH : μH[1] (univ : Set Y) ≠ ⊤) {u : ℝ} (hu : 0 < u) (S : Finset Y) (hS : 1 < S.card)
    (hsep : (↑S : Set Y).Pairwise fun x y => u < dist x y) :
    ∃ V : Finset Y, S ⊆ V ∧ (↑V : Set Y).Pairwise (fun x y => u < dist x y) ∧
      ∀ x : Y, ∃ v ∈ V, dist x v ≤ u := by
  let P := fun n : ℕ => ∃ V : Finset Y, V.card = n ∧ S ⊆ V ∧
    (↑V : Set Y).Pairwise fun x y => u < dist x y
  let B := ⌈2 * (μH[1] (univ : Set Y)).toReal / u⌉₊
  have hB (V : Finset Y) (hSV : S ⊆ V) (hs : (↑V : Set Y).Pairwise fun x y => u < dist x y) :
      V.card ≤ B := by
    have h := separated_card_length hY hH hu V (hS.trans_le (Finset.card_le_card hSV)) hs
    have hc : (V.card : ℝ) ≤ 2 * (μH[1] (univ : Set Y)).toReal / u :=
      (le_div_iff₀ hu).mpr (by linarith)
    have h' := hc.trans (Nat.le_ceil _)
    exact_mod_cast h'
  have hP : P S.card := ⟨S, rfl, fun _ h => h, hsep⟩
  obtain ⟨V, hV, hSV, hs⟩ := Nat.findGreatest_spec (P := P) (hB S (fun _ h => h) hsep) hP
  refine ⟨V, hSV, hs, fun x => ?_⟩
  by_contra! h
  have hx : x ∉ V := fun hx => (not_lt_of_ge hu.le) (by simpa using h x hx)
  have his : (↑(insert x V) : Set Y).Pairwise (fun a b => u < dist a b) := by
    rw [Finset.coe_insert, Set.pairwise_insert]
    exact ⟨hs, fun y hy _ => ⟨h y hy, by rw [dist_comm]; exact h y hy⟩⟩
  have hi : S ⊆ insert x V := hSV.trans (Finset.subset_insert _ _)
  have hmax := Nat.le_findGreatest (P := P) (hB (insert x V) hi his) ⟨_, rfl, hi, his⟩
  rw [Finset.card_insert_of_notMem hx, hV] at hmax
  omega

end Hausdorff

private theorem cover_cross (hY : IsPreconnected (univ : Set Y)) {u : ℝ} (hu : 0 ≤ u)
    {V : Finset Y} (hcover : ∀ x : Y, ∃ v ∈ V, dist x v ≤ u)
    {A : Finset Y} (hne : A.Nonempty) (hrest : (V \ A).Nonempty) :
    ∃ a ∈ A, ∃ b ∈ V \ A, dist a b ≤ 2 * u := by
  let B := fun (W : Finset Y) => ⋃ w ∈ W, Metric.closedBall w u
  have hc (W : Finset Y) : IsClosed (B W) := isClosed_biUnion_finset fun _ _ => Metric.isClosed_closedBall
  have hcov : (univ : Set Y) ⊆ B A ∪ B (V \ A) := by
    intro x _
    obtain ⟨v, hv, hx⟩ := hcover x
    by_cases ha : v ∈ A
    · exact Or.inl (mem_iUnion₂.mpr ⟨v, ha, hx⟩)
    · exact Or.inr (mem_iUnion₂.mpr ⟨v, Finset.mem_sdiff.mpr ⟨hv, ha⟩, hx⟩)
  by_contra! h
  have hdis : (univ : Set Y) ∩ (B A ∩ B (V \ A)) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.mp hx.2.1
    obtain ⟨b, hb, hxb⟩ := mem_iUnion₂.mp hx.2.2
    have ht := dist_triangle a x b
    rw [dist_comm a x] at ht
    exact (not_le_of_gt (h a ha b hb)) (ht.trans (by
      change dist x a ≤ u at hxa
      change dist x b ≤ u at hxb
      linarith))
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp hY _ _ (hc _) (hc _) hcov hdis with hno | hno
  · obtain ⟨b, hb⟩ := hrest
    exact notMem_empty b (hdis ▸ ⟨mem_univ b, hno (mem_univ b),
      mem_iUnion₂.mpr ⟨b, hb, by simpa using hu⟩⟩)
  · obtain ⟨a, ha⟩ := hne
    exact notMem_empty a (hdis ▸ ⟨mem_univ a, mem_iUnion₂.mpr ⟨a, ha, by simpa using hu⟩,
      hno (mem_univ a)⟩)

private theorem cheap_insert_after {P : List Y} {a b : Y} (ha : a ∈ P) :
    ∃ Q : List Y, Q.Perm (b :: P) ∧ listCycleLength Q ≤ listCycleLength P + 2 * dist a b := by
  obtain ⟨l, r, rfl⟩ := List.append_of_mem ha
  let Q := a :: b :: (r ++ l)
  let P' := a :: (r ++ l)
  have hperm : Q.Perm (b :: (l ++ a :: r)) :=
    (List.Perm.swap _ _ _).trans ((show ((a :: r) ++ l).Perm (l ++ (a :: r)) from List.perm_append_comm).cons _)
  have hrot := listCycleLength_rotate l (a :: r)
  have hdelta := listCycleLength_insert_delta a b [] (r ++ l)
  have htri := dist_triangle b a ((r ++ l).headD a)
  rw [dist_comm b a] at htri
  exact ⟨Q, hperm, by
    change listCycleLength (a :: b :: (r ++ l)) ≤ _
    change listCycleLength (l ++ a :: r) = listCycleLength P' at hrot
    change listCycleLength Q - listCycleLength P' =
      defect a b ((r ++ l).headD a) at hdelta
    unfold defect at hdelta
    linarith⟩

private theorem tour_of_cover (hY : IsPreconnected (univ : Set Y)) {u : ℝ} (hu : 0 ≤ u)
    {V : Finset Y} (hV : V.Nonempty) (hcover : ∀ x : Y, ∃ v ∈ V, dist x v ≤ u) :
    ∃ P : List Y, P.Nodup ∧ P.toFinset = V ∧ listCycleLength P ≤ 4 * u * (V.card - 1 : ℕ) := by
  have extend (k : ℕ) (l : List Y) (hl : l.Nodup) (hne : l ≠ []) (hs : l.toFinset ⊆ V)
      (hk : (V \ l.toFinset).card = k) :
      ∃ P : List Y, P.Nodup ∧ P.toFinset = V ∧ listCycleLength P ≤ listCycleLength l + 4 * u * k := by
    induction k generalizing l with
    | zero =>
      have he := Finset.card_eq_zero.mp hk
      exact ⟨l, hl, Finset.Subset.antisymm hs (Finset.sdiff_eq_empty_iff_subset.mp he), by simp⟩
    | succ k ih =>
      have hA : l.toFinset.Nonempty := by
        cases l with
        | nil => exact (hne rfl).elim
        | cons a r => exact ⟨a, by simp⟩
      have hrest := Finset.card_pos.mp (by omega : 0 < (V \ l.toFinset).card)
      obtain ⟨a, ha, b, hb, hdist⟩ := cover_cross hY hu hcover hA hrest
      obtain ⟨q, hq, hqcost⟩ := cheap_insert_after (b := b) (List.mem_toFinset.mp ha)
      have hb' := Finset.mem_sdiff.mp hb
      have hqs : q.toFinset = insert b l.toFinset := by
        rw [← List.toFinset_cons]
        ext x
        simpa only [List.mem_toFinset] using hq.mem_iff (a := x)
      have hqc : (V \ q.toFinset).card = k := by
        rw [hqs, Finset.sdiff_insert, Finset.card_erase_of_mem hb, hk]
        rfl
      obtain ⟨P, hP, hPt, hPc⟩ := ih q (hq.nodup_iff.mpr
        (List.nodup_cons.mpr ⟨fun h => hb'.2 (List.mem_toFinset.mpr h), hl⟩))
        (fun h => by simpa [h] using hq.length_eq) (hqs ▸ Finset.insert_subset hb'.1 hs) hqc
      refine ⟨P, hP, hPt, ?_⟩
      push_cast
      linarith
  obtain ⟨a, ha⟩ := hV
  have hk : (V \ ([a] : List Y).toFinset).card = V.card - 1 := by
    rw [show ([a] : List Y).toFinset = {a} by simp, Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem ha]
  obtain ⟨P, hP, ht, hc⟩ := extend (V.card - 1) [a] (by simp) (by simp)
    (by simpa using ha) hk
  exact ⟨P, hP, ht, by simpa [listCycleLength, pathFrom] using hc⟩

/-- Lemma `lem:sample-tour` (a tour through a finite sample), including the zero-cost samples of
cardinality zero or one. -/
theorem finite_sample_tour [MeasurableSpace Y] [BorelSpace Y]
    (hY : IsPreconnected (univ : Set Y)) (hH : μH[1] (univ : Set Y) ≠ ⊤) (S : Finset Y) :
    ∃ P : List Y, P.Nodup ∧ P.toFinset = S ∧ listCycleLength P ≤ 8 * (μH[1] (univ : Set Y)).toReal := by
  by_cases hcard : 1 < S.card
  · obtain ⟨u, hu, hS⟩ := exists_sample_separation S
    obtain ⟨V, hSV, hs, hcov⟩ := max_separated_extension hY hH hu S hcard hS
    have hv := hcard.trans_le (Finset.card_le_card hSV)
    obtain ⟨P, hp, het, hcost⟩ := tour_of_cover hY hu.le (Finset.card_pos.mp (by omega)) hcov
    let Q := P.filter (fun x => x ∈ S)
    have hq : Q.Sublist P := List.filter_sublist
    have hqf : Q.toFinset = S := by
      ext x
      simp only [Q, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
      exact ⟨And.right, fun hs => ⟨List.mem_toFinset.mp (het.symm ▸ hSV hs), hs⟩⟩
    have hrad := separated_card_length hY hH hu V hv hs
    have hcast : ((V.card - 1 : ℕ) : ℝ) ≤ V.card := by exact_mod_cast Nat.sub_le V.card 1
    refine ⟨Q, hp.sublist hq, hqf, (listCycleLength_sublist hq).trans (hcost.trans ?_)⟩
    nlinarith [mul_le_mul_of_nonneg_left hcast hu.le]
  · refine ⟨S.toList, Finset.nodup_toList _, Finset.toList_toFinset _, ?_⟩
    have hl := Finset.length_toList S
    cases he : S.toList with
    | nil => simp [listCycleLength]
    | cons a l =>
      rw [he] at hl
      have hl' : l.length = 0 := by simp only [List.length_cons] at hl; omega
      simp [List.length_eq_zero_iff.mp hl', listCycleLength, pathFrom]

end DeterministicInsertion.Extension
