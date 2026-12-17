module

public import DeterministicInsertion.ReadPassage

/-! A mistaken child supplies three ordered marks on one offline traversal: Lemma
`lem:mistake-scale` (Mistakes are small, `mistake_scale_small`) and Lemma `lem:mistake-witness`
(Witness of a mistake, `exists_mistakeMark`). -/

@[expose] public section

open Set
open scoped Classical

namespace DeterministicInsertion

variable {V β : Type*} [PseudoMetricSpace β]
variable (F : TourFrame β) (T : LevelTree V β)

theorem mistaken_child {p : V} {j : ℤ} (h : Mistaken F T p j) :
    ∃ x, x ≠ T.root ∧ T.parent x = p ∧ T.birth x = j - 1 ∧
      ¬ (nodeChart F T p j (T.point p) < nodeChart F T p j (T.point x) ↔ T.right x = true) := by
  by_contra! hnone
  refine h.2 fun x hne hx hup => ?_
  obtain ⟨hr, hp, hb⟩ := T.nonself_child hne hx hup
  exact hnone x hr hp hb

private theorem sign_compare {p x : V} (hp : p ≠ T.root) (hx : x ≠ T.root) (hpx : T.parent x = p) :
    T.right x = true ↔ (T.right p = true ↔
      dist (T.point (T.parent p)) (T.point p) ≤ dist (T.point (T.parent p)) (T.point x)) := by
  rw [T.sign x hx, hpx, ite_eq_right hp]
  by_cases h : dist (T.point (T.parent p)) (T.point p) ≤ dist (T.point (T.parent p)) (T.point x)
  · simp [h]
  · cases T.right p <;> simp [h]

theorem mistake_scale_small {p x : V} {j : ℤ} (ho : Oriented F T p j)
    (hx : x ≠ T.root) (hp : T.parent x = p) (hb : T.birth x = j - 1)
    (hbad : ¬ (nodeChart F T p j (T.point p) < nodeChart F T p j (T.point x) ↔ T.right x = true))
    (hsite : ∀ q, T.point q ∈ F.sites) : scale j < scale (T.birth p) / 10 := by
  by_contra! hbig
  let k := T.birth p
  let n := (k - j).toNat
  have hk : j ≤ k := ho.2.1
  have he : j + (n : ℤ) = k := by dsimp [n]; omega
  have hb₀ := T.child_birth_bounds hx hp hb
  have hb₁ := (T.edge p ho.1).2.2
  have hr := scale_pos j
  have hs := scale_pred j
  have hs' := scale_succ k
  have hε : ε * scale k = scale k / 100000000 := by unfold ε; ring
  have hd : 30 * (ε * scale k) < dist (T.point p) (T.point x) := by linarith [hb₀.1, scale_pos k]
  have hmatch := nodeChart_agrees_up F T ho (n := n) (he.le) (hsite p)
    (fun l _ => F.center_in_domain (hsite p) l)
    (fun l hl => F.in_domain (F.visited (hsite x)) (by
      linarith [hb₀.2, scale_strictMono.monotone hl.1, scale_pos l]))
    (by simpa only [he] using hd)
  rw [he] at hmatch
  have ho' := Oriented.up_at_site F T ho hk (le_refl k)
  have hChart := ho'.chart
  have hm := F.in_domain (j := k) (F.visited (hsite (T.parent p))) (by
    rw [dist_comm]; exact hb₁.2.1.trans (by linarith [scale_pos k]))
  have hmx := F.in_domain (j := k) (F.visited (hsite x)) (by
    linarith [hb₀.2, scale_strictMono.monotone hk, scale_pos k])
  have hcorrect := hChart.chart.bit_correct hm (F.center_in_domain (hsite p) k) hmx
    (mul_nonneg ε_pos.le (scale_pos k).le) (by linarith)
    (hb₀.2.trans ((scale_strictMono.monotone hk).trans hb₁.1.le))
  have hbirth := birth_chart_order F T ho' hsite
  have hsign := sign_compare T ho.1 hx hp
  apply hbad
  rw [hmatch]
  tauto

/-- The witness of a mistake of Lemma `lem:mistake-witness` (Witness of a mistake), for a node `p`
at level `j` and its misplaced child `child`, of birth level `j - 1`. The curve is read forwards
(`reverse = false`, the direction `+1`) or backwards (`reverse = true`, the direction `-1`) by
`F.readWalk reverse`, and `a`, `m`, `x` are the read times of the times `t`, `m`, `q` of the lemma.
These times lie in `[0, L]` (`a_inside`, `m_inside`, `x_inside`), and `a < m` says that `t` comes
before `m` in the direction (`a_before`). The other fields are the properties (i) to (iv) of the
lemma: (i) is `a_exact`, `m_near`, and `x_near`; (ii) is `case_order`; (iii) is `big_close` and
`big_defect` (the arc between the times `t` and `m` lies in `B(p, 8 r_b)` and is
`(ε r_b / 100)`-straight, where `b` is the birth level of `p`); and (iv) is `small_close` and
`small_defect` (the arc between the times `m` and `q` lies in `B(p, 8 r_j)` and is
`(ε r_j / 100)`-straight). -/
structure MistakeMark (p : V) (j : ℤ) where
  child : V
  child_nonroot : child ≠ T.root
  child_parent : T.parent child = p
  child_birth : T.birth child = j - 1
  reverse : Bool
  a : ℝ
  m : ℝ
  x : ℝ
  a_inside : readTime reverse a ∈ Icc 0 F.length
  m_inside : readTime reverse m ∈ Icc 0 F.length
  x_inside : readTime reverse x ∈ Icc 0 F.length
  a_exact : F.readWalk reverse a = T.point (T.parent p)
  m_near : dist (F.readWalk reverse m) (T.point p) ≤ 4 * (ε * scale j)
  x_near : dist (F.readWalk reverse x) (T.point child) ≤ 4 * (ε * scale j)
  a_before : a < m
  case_order :
    (x < m ∧ dist (T.point p) (T.point child) ≤ defect (T.point (T.parent p)) (T.point child) (T.point p)) ∨
    (m < x ∧ dist (T.point p) (T.point child) ≤ defect (T.point (T.parent p)) (T.point p) (T.point child))
  big_close : ∀ t ∈ uIcc a m, dist (T.point p) (F.readWalk reverse t) ≤ 8 * scale (T.birth p)
  small_close : ∀ t ∈ uIcc m x, dist (T.point p) (F.readWalk reverse t) ≤ 8 * scale j
  big_defect : DefectOn (F.readWalk reverse) a m (ε * scale (T.birth p) / 100)
  small_defect : DefectOn (F.readWalk reverse) (min m x) (max m x) (ε * scale j / 100)

namespace MistakeMark

variable {F T} {p : V} {j : ℤ} (M : MistakeMark F T p j)

/-- The defects of the arc of property (iii) of a `MistakeMark` with its endpoints. -/
theorem big_defect_at {t : ℝ} (ht : t ∈ uIcc M.a M.m) :
    defect (F.readWalk M.reverse M.a) (F.readWalk M.reverse t) (F.readWalk M.reverse M.m) ≤
      ε * scale (T.birth p) / 100 := by
  rw [uIcc_of_le M.a_before.le] at ht
  exact M.big_defect le_rfl ht.1 ht.2 le_rfl

/-- The defects of the arc of property (iv) of a `MistakeMark` with its endpoints. -/
theorem small_defect_at {t : ℝ} (ht : t ∈ uIcc M.m M.x) :
    defect (F.readWalk M.reverse M.m) (F.readWalk M.reverse t) (F.readWalk M.reverse M.x) ≤
      ε * scale j / 100 := by
  rcases le_total M.m M.x with h | h
  · rw [uIcc_of_le h] at ht
    exact M.small_defect (min_le_left _ _) ht.1 ht.2 (le_max_right _ _)
  · rw [uIcc_of_ge h] at ht
    exact (defect_reverse _ _ _).symm.trans_le
      (M.small_defect (min_le_right _ _) ht.1 ht.2 (le_max_left _ _))

end MistakeMark

private theorem birth_passage {p : V} (h : Oriented F T p (T.birth p)) (hsite : ∀ q, T.point q ∈ F.sites) :
    ∃ (rev : Bool) (a b m : ℝ), F.readInside rev a b ∧ m ∈ Icc a b ∧
      F.readWalk rev m = T.point (T.parent p) ∧
      BallPassage (F.readWalk rev) (T.point p) (8 * scale (T.birth p)) a b ∧
      inward F T p (T.birth p) (F.readWalk rev a) ≤ inward F T p (T.birth p) (F.readWalk rev b) := by
  let H := scale (T.birth p)
  have hreg := inward_regular F T h
  have hH : 0 < H := scale_pos _
  obtain ⟨m, hm, he⟩ := F.visited (hsite (T.parent p))
  have h₀ : 8 * H ≤ dist (T.point p) (F.walk 0) := by linarith [hreg.start_far]
  have h₁ : 8 * H ≤ dist (T.point p) (F.walk F.length) := by rw [← F.closed]; exact h₀
  have h₂ : dist (T.point p) (F.walk m) < 8 * H := by
    rw [he, dist_comm]
    have h₃ := (T.edge p h.1).2.2.2.1
    linarith [scale_succ (T.birth p)]
  obtain ⟨a, b, ha, ham, hmb, hb, hP⟩ :=
    exists_ballPassage F.continuous hm.1 hm.2 h₀ h₁ h₂
  by_cases hh : inward F T p (T.birth p) (F.walk a) ≤ inward F T p (T.birth p) (F.walk b)
  · exact ⟨false, a, b, m, fun t ht => ⟨ha.trans ht.1, ht.2.trans hb⟩, ⟨ham, hmb⟩, he, hP, hh⟩
  · refine ⟨true, -b, -a, -m, ?_, ⟨neg_le_neg hmb, neg_le_neg ham⟩, ?_, ?_, ?_⟩
    · intro t ht
      exact ⟨ha.trans (by simpa [readTime] using neg_le_neg ht.2),
        (show readTime true t ≤ b by simpa [readTime] using neg_le_neg ht.1).trans hb⟩
    · simpa [TourFrame.readWalk, readTime] using he
    · refine ⟨neg_le_neg hP.ordered, ?_, ?_, ?_⟩
      · simpa [TourFrame.readWalk, readTime] using hP.right_eq
      · simpa [TourFrame.readWalk, readTime] using hP.left_eq
      · intro t ht
        exact hP.inside ⟨by simpa [TourFrame.readWalk, readTime] using neg_le_neg ht.2,
          by simpa [TourFrame.readWalk, readTime] using neg_le_neg ht.1⟩
    · simpa [TourFrame.readWalk, readTime] using le_of_not_ge hh

/-- **Lemma `lem:mistake-witness` (Witness of a mistake).** Let `p` be mistaken at level `j`, and
let `x` be a child of `p` with birth level `j - 1` that violates the condition of Definition
`def:good` (Oriented, good, mistaken, and bad nodes). Then there is a witness of the mistake for
this child `x`: a `MistakeMark F T p j` whose `child` is `x`, that is, a direction and times `t`,
`m`, `q` in `[0, L]`, with `t` before `m` in this direction, that have the properties (i) to (iv)
of the lemma (see `MistakeMark`). -/
theorem exists_mistakeMark {p x : V} {j : ℤ} (h : Mistaken F T p j) (hx : x ≠ T.root)
    (hp : T.parent x = p) (hbirth : T.birth x = j - 1)
    (hbad : ¬ (nodeChart F T p j (T.point p) < nodeChart F T p j (T.point x) ↔ T.right x = true))
    (hsite : ∀ q, T.point q ∈ F.sites) :
    ∃ M : MistakeMark F T p j, M.child = x := by
  let H := T.birth p
  let n := (H - j).toNat
  have hj : j ≤ H := h.1.2.1
  have he : H - (n : ℤ) = j := by dsimp [n]; omega
  have hn : scale j < scale H / 10 := mistake_scale_small F T h.1 hx hp hbirth hbad hsite
  have hH := Oriented.up_at_site F T h.1 h.1.2.1 (le_refl _)
  obtain ⟨rev, a, b, t, hi, ht, ha, hP, hord⟩ := birth_passage F T hH hsite
  have hnear : dist (T.point p) (F.readWalk rev t) ≤ 2 * scale H := by
    rw [ha, dist_comm]
    linarith [(T.edge p h.1.1).2.2.2.1, scale_pos H, scale_succ H]
  obtain ⟨u, v, w, hau, hvb, hw, hP', hwnear, hwOrd⟩ :=
    follow_inward F T (K := H) (n := n) (he.symm ▸ h.1) le_rfl (hsite p) hP hi ht hnear hord
  rw [he] at hP' hwnear hwOrd
  have hi' := hi.mono hau hvb
  have hmem {b : Bool} {a c : ℝ} (hh : F.readInside b a c) {k : ℤ}
      (H₀ : BallPassage (F.readWalk b) (T.point p) (8 * scale k) a c) (t : ℝ) (ht : t ∈ Icc a c) :
      F.readWalk b t ∈ F.domain (T.point p) k :=
    F.in_domain (F.readWalk_mem hh ht) ((H₀.inside ht).trans (by linarith [scale_pos k]))
  have hγ := F.readWalk_continuous rev
  have hc := inward_regular F T h.1
  have hco := inward_regular F T hH
  have hδ := F.read_defects hc.defects hP'.ordered hi' fun t ht =>
    (hP'.inside ht).trans (by linarith [scale_pos j])
  have hδH := F.read_defects hco.defects hP.ordered hi fun t ht =>
    (hP.inside ht).trans (by linarith [scale_pos H])
  have hε : ε * scale j = scale j / 100000000 := by unfold ε; ring
  have hεH : ε * scale H = scale H / 100000000 := by unfold ε; ring
  have hr := scale_pos j
  have hR := scale_pos H
  have hxb := T.child_birth_bounds hx hp hbirth
  have hmX := F.in_domain (F.visited (hsite x)) (j := j) (by linarith [hxb.2])
  have hvisit {q : β} (hqm : q ∈ F.domain (T.point p) j) (hd : dist (T.point p) q ≤ 2 * scale j) :=
    hP'.visits_inner_ball hγ.continuousOn hc.chart (hmem hi' hP') (F.center_in_domain (hsite p) j)
      hc.centered hδ hwOrd hw hwnear (by linarith : 0 ≤ ε * scale j)
      (by linarith : 0 ≤ ε * scale j / 100) (by linarith) hqm hd
  obtain ⟨m, hm, hmm⟩ := hvisit (F.center_in_domain (hsite p) j) (by linarith [dist_self (T.point p)])
  obtain ⟨q, hq, hqq⟩ := hvisit hmX (by linarith [hxb.2])
  have hsub {t : ℝ} (ht : t ∈ Icc u v) : t ∈ Icc a b := ⟨hau.trans ht.1, ht.2.trans hvb⟩
  have hparent := inward_parent_negative F T hH hsite
  have haNeg : inward F T p H (F.readWalk rev t) < -(scale H) + ε * scale H := by
    have hb := (hco.chart.bounds (F.center_in_domain (hsite p) H) (hmem hi hP t ht)).2
    rw [ha, hco.centered, zero_sub, abs_neg, abs_of_nonpos hparent.le, dist_comm] at hb
    rw [ha]
    linarith [(T.edge p h.1.1).2.2.1]
  have hAfter {y : ℝ} (hy : y ∈ Icc u v) (hyD : dist (T.point p) (F.readWalk rev y) ≤ 2 * scale j) :
      t < y := by
    by_contra! heq
    have hb := (hco.chart.bounds (F.center_in_domain (hsite p) H) (hmem hi hP y (hsub hy))).1
    rw [hco.centered, zero_sub, abs_neg] at hb
    have hback := hδH.backtracking hco.chart (hmem hi hP) hord (hsub hy).1 heq ht.2
    linarith [neg_abs_le (inward F T p H (F.readWalk rev y))]
  have ht_m := hAfter hm (by rw [dist_comm]; linarith)
  have ht_q := hAfter hq (by
    have htri := dist_triangle (T.point p) (T.point x) (F.readWalk rev q)
    rw [dist_comm (T.point x) (F.readWalk rev q)] at htri
    linarith [hxb.2])
  have hdist4m : dist (F.readWalk rev m) (T.point p) ≤ 4 * (ε * scale j) := by linarith
  have hdist4q : dist (F.readWalk rev q) (T.point x) ≤ 4 * (ε * scale j) := by linarith
  have hgap : 20 * (ε * scale j) < |inward F T p j (T.point x)| := by
    have hb := (hc.chart.bounds (F.center_in_domain (hsite p) j) hmX).2
    rw [hc.centered, zero_sub, abs_neg] at hb
    linarith [hxb.1, scale_pred j]
  have hcase : (q < m ∧ dist (T.point p) (T.point x) ≤ defect (T.point (T.parent p)) (T.point x) (T.point p)) ∨
      (m < q ∧ dist (T.point p) (T.point x) ≤ defect (T.point (T.parent p)) (T.point p) (T.point x)) := by
    have hsign := sign_compare T h.1.1 hx hp
    have hpos' := abs_pos.mp (show 0 < |inward F T p j (T.point x)| by linarith)
    rcases hpos'.lt_or_gt with hn' | hp'
    · left
      have hgap' := hgap
      rw [abs_of_neg hn'] at hgap'
      have hgap'' : ε * scale j / 100 + 12 * (ε * scale j) <
          inward F T p j (T.point p) - inward F T p j (T.point x) := by rw [hc.centered]; linarith
      refine ⟨hδ.visits_in_order hc.chart (hmem hi' hP') hwOrd hq hm hmX (F.center_in_domain (hsite p) j)
        hdist4q hdist4m hgap'', marked_defect_of_comparison ?_⟩
      have hzero := h.1.chart.centered
      cases hrp : T.right p <;> cases hrx : T.right x <;>
        simp [inward, hrp, hrx, hzero] at hbad hsign hn' <;> linarith
    · right
      have hgap' := hgap
      rw [abs_of_pos hp'] at hgap'
      have hgap'' : ε * scale j / 100 + 12 * (ε * scale j) <
          inward F T p j (T.point x) - inward F T p j (T.point p) := by rw [hc.centered]; linarith
      refine ⟨hδ.visits_in_order hc.chart (hmem hi' hP') hwOrd hm hq (F.center_in_domain (hsite p) j)
        hmX hdist4m hdist4q hgap'', marked_defect_of_reverse_comparison ?_⟩
      have hzero := h.1.chart.centered
      cases hrp : T.right p <;> cases hrx : T.right x <;>
        simp [inward, hrp, hrx, hzero] at hbad hsign hp' <;> linarith
  refine ⟨⟨x, hx, hp, hbirth, rev, t, m, q, hi t ht, hi m (hsub hm), hi q (hsub hq), ha,
    hdist4m, hdist4q, ht_m, hcase, ?_, ?_, ?_, ?_⟩, rfl⟩
  · intro y hy
    rw [uIcc_of_le ht_m.le] at hy
    exact hP.inside ⟨ht.1.trans hy.1, hy.2.trans (hsub hm).2⟩
  · intro y hy
    exact hP'.inside (uIcc_subset_Icc hm hq hy)
  · intro y₁ y₂ y₃ h₁ h₂ h₃ h₄
    exact hδH (ht.1.trans h₁) h₂ h₃ (h₄.trans (hsub hm).2)
  · intro y₁ y₂ y₃ h₁ h₂ h₃ h₄
    exact hδ ((le_min hm.1 hq.1).trans h₁) h₂ h₃ (h₄.trans (max_le hm.2 hq.2))

end DeterministicInsertion
