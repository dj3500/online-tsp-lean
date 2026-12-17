module

public import DeterministicInsertion.SelectedMarks

/-! Charging a single selected mistake per label, with the displaced marks paid separately. -/

@[expose] public section

open Set Finset
open scoped BigOperators Classical

namespace DeterministicInsertion

variable {V β : Type*} [PseudoMetricSpace β]

private theorem nearby_regular_card (F : TourFrame β) (T : LevelTree V β) {j : ℤ}
    (X : Finset V) (q : β) (hsite : ∀ p ∈ X, T.point p ∈ F.sites)
    (hreg : ∀ p ∈ X, Oriented F T p j) (hnear : ∀ p ∈ X, dist (T.point p) q ≤ 8 * scale j) :
    X.card ≤ 40 := by
  classical
  rcases X.eq_empty_or_nonempty with h | ⟨z, hz⟩
  · simp [h]
  have hc := (hreg z hz).chart
  have ht (x : V) (hx : x ∈ X) : dist (T.point z) (T.point x) ≤ 16 * scale j := by
    have h := dist_triangle (T.point z) q (T.point x)
    rw [dist_comm q (T.point x)] at h
    linarith [hnear z hz, hnear x hx]
  have hh := ChartOn.card_near_site (scale_pos j) hc.chart
    (F.center_in_domain (hsite z hz) j) (X.image T.point)
    (fun x hx => by
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
      exact ⟨F.in_domain (F.visited (hsite p hp)) ((ht p hp).trans (by linarith [scale_pos j])), ht p hp⟩)
    (by
      intro x hx y hy hne
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
      obtain ⟨w, hw, rfl⟩ := mem_image.mp hy
      exact T.separated j p w (fun he => hne (congrArg T.point he)) (hreg p hp).level (hreg w hw).level)
  simpa only [card_image_of_injective _ T.point_inj] using hh

namespace SelectedMarks

variable {F : TourFrame β} {T : LevelTree V β} (D : SelectedMarks F T)

theorem pivot_stage_le_birth (p : D.chosen) : D.level p - 1 ≤ T.birth p := by
  have := (D.oriented p).2.1
  omega

theorem labels_between_big (p : D.chosen) (hn : ¬ D.flagged p) {m : D.Mark}
    (hst : T.birth p ≤ D.stage m) (hm : D.inInterval p true m) :
    D.label m = D.label (D.pivotMark p) ∨ D.label m = D.label (D.parentMark p) := by
  let w := D.witness p
  let t := readTime w.reverse (D.time m)
  have hdisp : D.displacement m ≤ scale (T.birth p) / 20 := by
    by_contra! h
    exact hn ⟨true, m, hm, h⟩
  have hd := w.big_defect_at (show t ∈ uIcc w.a w.m from hm)
  have hτ : defect (F.readWalk w.reverse w.a) (F.walk (D.time m)) (F.readWalk w.reverse w.m) ≤
      ε * scale (T.birth p) / 100 := by simpa only [t, TourFrame.readWalk, readTime_readTime] using hd
  have ha := w.a_exact
  have he := (T.edge p (D.oriented p).1).2.2.2.1
  have he' := scale_succ (T.birth p)
  have hε : ε * scale (T.birth p) = scale (T.birth p) / 100000000 := by unfold ε; ring
  have hmr := w.m_near
  rw [dist_comm] at hmr
  have hmr' : dist (T.point p) (F.readWalk w.reverse w.m) ≤ 4 * (ε * scale (T.birth p)) :=
    hmr.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (scale_strictMono.monotone (D.oriented p).2.1) ε_pos.le) (by norm_num))
  have hsum : dist (T.point (T.parent p)) (T.point p) + ε * scale (T.birth p) / 100 +
      2 * (dist (T.point (T.parent p)) (F.readWalk w.reverse w.a) +
        dist (D.label m) (F.walk (D.time m)) + dist (T.point p) (F.readWalk w.reverse w.m)) ≤
      2 * scale (T.birth p) := by
    rw [ha, dist_self, dist_comm (D.label m)]
    change _ + _ + 2 * (0 + D.displacement m + _) ≤ _
    linarith [scale_pos (T.birth p)]
  have h₀ : T.At (T.birth p) (D.site m) := (D.site_at_stage m).of_le hst
  have h₁ : T.At (T.birth p) (T.parent p) :=
    (show T.At (T.birth p + 1) (T.parent p) from (T.edge p (D.oriented p).1).2.1).of_le (by omega)
  have h₂ : T.At (T.birth p) p := Or.inr le_rfl
  have hh := mark_only_endpoints hτ hsum
    (fun h => T.separated _ _ _ (fun he => h (congrArg T.point he).symm) h₁ h₀)
    (fun h => T.separated _ _ _ (fun he => h (congrArg T.point he)) h₀ h₂)
  simpa only [label_pivot, label_parent] using hh.symm

theorem labels_between_small (p : D.chosen) (hn : ¬ D.flagged p) {m : D.Mark}
    (hst : D.level p - 1 ≤ D.stage m) (hm : D.inInterval p false m) :
    D.label m = D.label (D.pivotMark p) ∨ D.label m = D.label (D.childMark p) := by
  let w := D.witness p
  let t := readTime w.reverse (D.time m)
  let R := scale (D.level p)
  let r := scale (D.level p - 1)
  have hdisp : D.displacement m ≤ R / 20 := by
    by_contra! h
    exact hn ⟨false, m, hm, h⟩
  have hd := w.small_defect_at (show t ∈ uIcc w.m w.x from hm)
  have hτ : defect (F.readWalk w.reverse w.m) (F.walk (D.time m)) (F.readWalk w.reverse w.x) ≤
      ε * R / 100 := by simpa only [t, TourFrame.readWalk, readTime_readTime] using hd
  have hdist := (T.child_birth_bounds w.child_nonroot w.child_parent w.child_birth).2
  have hmr := w.m_near
  have hxr := w.x_near
  rw [dist_comm] at hmr hxr
  have he : ε * R = R / 100000000 := by unfold ε; ring
  have hs : r = (2 / 3) * R := scale_pred _
  have hsum : dist (T.point p) (T.point w.child) + (ε * R / 100) +
      2 * (dist (T.point p) (F.readWalk w.reverse w.m) +
        dist (D.label m) (F.walk (D.time m)) + dist (T.point w.child) (F.readWalk w.reverse w.x)) ≤ 2 * r := by
    rw [dist_comm (D.label m)]
    change _ + _ + 2 * (_ + D.displacement m + _) ≤ _
    change _ ≤ R at hdist
    change _ ≤ 4 * (ε * R) at hmr hxr
    linarith [scale_pos (D.level p)]
  have h₀ : T.At (D.level p - 1) (D.site m) := (D.site_at_stage m).of_le hst
  have h₁ : T.At (D.level p - 1) p := (D.oriented p).level.of_le (by omega)
  have h₂ : T.At (D.level p - 1) w.child := Or.inr w.child_birth.ge
  exact mark_only_endpoints hτ hsum
    (fun h => T.separated _ _ _ (fun he => h (congrArg T.point he).symm) h₁ h₀)
    (fun h => T.separated _ _ _ (fun he => h (congrArg T.point he)) h₀ h₂)

theorem unflagged_credit (p : D.chosen) (hn : ¬ D.flagged p) :
    scale (D.level p - 1) < D.final.credit (T.point p) := by
  let w := D.witness p
  let H := T.birth p
  let r := D.level p - 1
  let A := D.phase H
  let B := D.phase r
  let a := D.parentMark p
  let b := D.pivotMark p
  let x := D.childMark p
  have hAb : b ∈ A.tour := D.at_mem.mpr (by simp [b, H])
  have hAa : a ∈ A.tour := D.at_mem.mpr (by simp [a, H])
  have hBb : b ∈ B.tour := D.at_mem.mpr (by simp [b, r, D.pivot_stage_le_birth p])
  have hBx : x ∈ B.tour := D.at_mem.mpr (by simp [x, r])
  obtain ⟨l, u, he⟩ := List.append_of_mem hAb
  obtain ⟨l', u', he'⟩ := List.append_of_mem hBb
  have hA := D.at_time_ordered H
  have hB := D.at_time_ordered r
  change A.tour.Pairwise _ at hA
  change B.tour.Pairwise _ at hB
  rw [he] at hA hAa
  rw [he'] at hB hBx
  have hlabels₀ m (hm : m ∈ l ++ b :: u) (ht : D.time m ∈ uIcc (D.time b) (D.time a)) :
      D.label m = D.label b ∨ D.label m = D.label a := by
    have hst := D.at_mem.mp (show m ∈ A.tour by rw [he]; exact hm)
    apply D.labels_between_big p hn hst
    apply D.interval_big_iff.mpr
    rw [Set.uIcc_comm]
    exact ht
  have hlabels₁ m (hm : m ∈ l' ++ b :: u') (ht : D.time m ∈ uIcc (D.time b) (D.time x)) :
      D.label m = D.label b ∨ D.label m = D.label x := by
    have hst := D.at_mem.mp (show m ∈ B.tour by rw [he']; exact hm)
    exact D.labels_between_small p hn hst (D.interval_small_iff.mpr ht)
  have hb₀ : D.label a ≠ D.label b := by
    dsimp only [a, b]
    rw [label_parent, label_pivot]
    intro he
    have hd := (T.edge p (D.oriented p).1).2.2.1
    rw [he, dist_self] at hd
    exact (not_lt_of_ge (scale_pos _).le) hd
  have hb₁ : D.label x ≠ D.label b := by
    dsimp only [x, b]
    rw [label_child, label_pivot]
    intro he
    have hd := (T.child_birth_bounds w.child_nonroot w.child_parent w.child_birth).1
    rw [he, dist_self] at hd
    exact (not_lt_of_ge (scale_pos _).le) hd
  have htrans := D.at_trace (D.pivot_stage_le_birth p)
  have hnodup := (D.trace_to_stage H).nodup (by simp [PolygonState.empty])
  have hleft := htrans.account_left (D.at_healthy H) (D.at_credit_nonneg H) he he' hnodup
  have hright := htrans.account_right (D.at_healthy H) (D.at_credit_nonneg H) he he' hnodup
  have hcredit : dist (T.point p) (T.point w.child) ≤ B.credit (T.point p) := by
    by_cases hrev : (D.witness p).reverse
    · have h₀ : D.time b < D.time a := by
        simpa [a, b, readTime, hrev] using neg_lt_neg w.a_before
      have h₁ := rightNeighbor_of_marks D.label D.time hA hAa h₀ hb₀ hlabels₀
      dsimp only at hright
      rw [h₁] at hright
      rcases w.case_order with ⟨hxb, hdef⟩ | ⟨hbx, hdef⟩
      · have ht : D.time b < D.time x := by simpa [b, x, readTime, hrev] using neg_lt_neg hxb
        have h₂ := rightNeighbor_of_marks D.label D.time hB hBx ht hb₁ hlabels₁
        have hh := hright.1
        rw [h₂] at hh
        exact hdef.trans (by simpa [a, b, x] using hh)
      · have ht : D.time x < D.time b := by simpa [b, x, readTime, hrev] using neg_lt_neg hbx
        have h₂ := leftNeighbor_of_marks D.label D.time hB hBx ht hb₁ hlabels₁
        have hh := hright.2
        rw [h₂] at hh
        exact hdef.trans (by simpa [a, b, x] using hh)
    · have h₀ : D.time a < D.time b := by simpa [a, b, readTime, hrev] using w.a_before
      have h₁ := leftNeighbor_of_marks D.label D.time hA hAa h₀ hb₀ hlabels₀
      dsimp only at hleft
      rw [h₁] at hleft
      rcases w.case_order with ⟨hxb, hdef⟩ | ⟨hbx, hdef⟩
      · have ht : D.time x < D.time b := by simpa [b, x, readTime, hrev] using hxb
        have h₂ := leftNeighbor_of_marks D.label D.time hB hBx ht hb₁ hlabels₁
        have hh := hleft.1
        rw [h₂] at hh
        exact hdef.trans (by simpa [a, b, x] using hh)
      · have ht : D.time b < D.time x := by simpa [b, x, readTime, hrev] using hbx
        have h₂ := rightNeighbor_of_marks D.label D.time hB hBx ht hb₁ hlabels₁
        have hh := hleft.2
        rw [h₂] at hh
        exact hdef.trans (by simpa [a, b, x] using hh)
  exact ((T.child_birth_bounds w.child_nonroot w.child_parent w.child_birth).1.trans_le hcredit).trans_le
    ((D.trace_stage_to_final r).credit_le _)

noncomputable def flaggedSet : Finset D.chosen := univ.filter D.flagged

theorem flagged_cost (hsite : ∀ q, T.point q ∈ F.sites) :
    ∑ p ∈ D.flaggedSet, scale (D.level p) ≤ 4800 * D.totalDisplacement := by
  let I := D.flaggedSet.attach
  have hflag (p : D.flaggedSet) : D.flagged p := (mem_filter.mp p.2).2
  choose b m hm hlarge using hflag
  let height := fun p : D.flaggedSet => D.height p (b p)
  have hcount (q : D.Mark) (j : ℤ) :
      ((I.filter fun p => m p = q).filter fun p => height p = j).card ≤ 80 := by
    let K := (I.filter fun p => m p = q).filter fun p => height p = j
    have hside (side : Bool) : (K.filter fun p => b p = side).card ≤ 40 := by
      let f := fun p : D.flaggedSet => ((p : D.chosen) : V)
      let A := K.filter fun p => b p = side
      have hinj : Function.Injective f := fun _ _ he => Subtype.ext (Subtype.ext he)
      have hor : ∀ p ∈ A.image f, Oriented F T p j := by
        intro p hp
        obtain ⟨u, hu, rfl⟩ := mem_image.mp hp
        have hj := (mem_filter.mp (mem_filter.mp hu).1).2
        rw [← hj]
        exact D.height_oriented _ _
      have hclose : ∀ p ∈ A.image f, dist (T.point p) (F.walk (D.time q)) ≤ 8 * scale j := by
        intro p hp
        obtain ⟨u, hu, rfl⟩ := mem_image.mp hp
        have hj := (mem_filter.mp (mem_filter.mp hu).1).2
        have hq := (mem_filter.mp (mem_filter.mp (mem_filter.mp hu).1).1).2
        have h := D.interval_close (hm u)
        change dist (T.point (f u)) (F.walk (D.time (m u))) ≤ 8 * scale (height u) at h
        rwa [hq, hj] at h
      simpa only [card_image_of_injective _ hinj] using
        nearby_regular_card F T (A.image f) (F.walk (D.time q)) (fun p _ => hsite p) hor hclose
    have hsubset : K ⊆ (K.filter fun p => b p = false) ∪ (K.filter fun p => b p = true) := by
      intro p hp
      cases hb : b p
      · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨hp, hb⟩))
      · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨hp, hb⟩))
    exact ((Finset.card_le_card hsubset).trans (card_union_le _ _)).trans (by linarith [hside false, hside true])
  have hsum (q : D.Mark) : ∑ p ∈ I.filter (fun p => m p = q), scale (height p) ≤ 4800 * D.displacement q :=
    displacement_charge _ height dist_nonneg
      (fun p hp => by
        have h := hlarge p
        rw [(mem_filter.mp hp).2] at h
        linarith)
      (hcount q)
  rw [← sum_attach (s := D.flaggedSet) (f := fun p => scale (D.level p))]
  calc
    _ ≤ ∑ p ∈ I, scale (height p) :=
      sum_le_sum fun p _ => scale_strictMono.monotone (D.height_ge_level p (b p))
    _ = ∑ q : D.Mark, ∑ p ∈ I.filter (fun p => m p = q), scale (height p) := by
      rw [sum_fiberwise_eq_sum_filter]
      simp
    _ ≤ 4800 * D.totalDisplacement := by
      rw [totalDisplacement, mul_sum]
      exact sum_le_sum fun q _ => hsum q

theorem total_credit_le :
    ∑ p : D.chosen, D.final.credit (T.point p) ≤ 3 * listCycleLength (D.final.tour.map D.label) := by
  let f := fun p : D.chosen => T.point p
  have hf : Function.Injective f := fun p q h => Subtype.ext (T.point_inj h)
  rw [← sum_image hf.injOn]
  simpa only [PolygonState.empty, List.map_nil, listCycleLength, sum_const_zero, sub_zero, zero_add]
    using D.trace_final.total_le (univ.image f)

theorem weight_le (hsite : ∀ q, T.point q ∈ F.sites) : D.weight ≤ 5 * F.length := by
  have h₀ := D.flagged_cost hsite
  have hf (p : D.chosen) : 0 ≤ D.final.credit (T.point p) := D.trace_final.credit_le _
  have h₁ : ∑ p ∈ univ \ D.flaggedSet, scale (D.level p) ≤
      (3 / 2) * ∑ p : D.chosen, D.final.credit (T.point p) := by
    rw [mul_sum]
    refine sum_le_sum_of_subset_of_nonneg (sdiff_subset) ?_ |>.trans' (sum_le_sum ?_)
    · exact fun p _ _ => mul_nonneg (by norm_num) (hf p)
    · intro p hp
      have hn : ¬ D.flagged p := fun h =>
        (mem_sdiff.mp hp).2 (mem_filter.mpr ⟨mem_univ _, h⟩)
      have h := D.unflagged_credit p hn
      rw [scale_pred] at h
      linarith
  have hsplit := sum_sdiff (f := fun p : D.chosen => scale (D.level p)) (subset_univ D.flaggedSet)
  have hw : D.weight ≤ 4800 * D.totalDisplacement + (3 / 2) * ∑ p : D.chosen, D.final.credit (T.point p) := by
    unfold weight
    linarith
  exact mistake_budget F.nonneg D.total_displacement_le D.final_length_le D.total_credit_le hw

end SelectedMarks

end DeterministicInsertion
