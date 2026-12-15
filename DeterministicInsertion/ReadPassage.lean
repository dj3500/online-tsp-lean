module

public import DeterministicInsertion.Orientation

/-! Reading a passage in either direction and following it down a regular run. -/

@[expose] public section

open Set

namespace DeterministicInsertion

variable {V β : Type*} [PseudoMetricSpace β]

def readTime (rev : Bool) (t : ℝ) : ℝ := if rev then -t else t

@[simp] theorem readTime_readTime (rev : Bool) (t : ℝ) : readTime rev (readTime rev t) = t := by
  cases rev <;> simp [readTime]

theorem readTime_mem_uIcc (rev : Bool) {a b t : ℝ} :
    readTime rev t ∈ uIcc a b ↔ t ∈ uIcc (readTime rev a) (readTime rev b) := by
  cases rev
  · rfl
  · simp only [readTime, ite_true, mem_uIcc]
    constructor
    · rintro (⟨ha, hb⟩ | ⟨ha, hb⟩)
      · exact Or.inr ⟨by linarith, by linarith⟩
      · exact Or.inl ⟨by linarith, by linarith⟩
    · rintro (⟨ha, hb⟩ | ⟨ha, hb⟩)
      · exact Or.inr ⟨by linarith, by linarith⟩
      · exact Or.inl ⟨by linarith, by linarith⟩

variable (F : TourFrame β)

def TourFrame.readWalk (rev : Bool) (t : ℝ) : β := F.walk (readTime rev t)

def TourFrame.readInside (rev : Bool) (a b : ℝ) : Prop :=
  ∀ t ∈ Icc a b, readTime rev t ∈ Icc 0 F.length

theorem TourFrame.readInside.mono {F : TourFrame β} {rev : Bool} {a b c d : ℝ}
    (h : F.readInside rev a b) (ha : a ≤ c) (hb : d ≤ b) : F.readInside rev c d :=
  fun t ht => h t ⟨ha.trans ht.1, ht.2.trans hb⟩

theorem TourFrame.readWalk_continuous (rev : Bool) : Continuous (F.readWalk rev) := by
  cases rev
  · exact F.continuous
  · exact F.continuous.comp continuous_neg

theorem TourFrame.readWalk_mem {rev : Bool} {a b t : ℝ} (h : F.readInside rev a b)
    (ht : t ∈ Icc a b) : F.readWalk rev t ∈ F.walk '' Icc 0 F.length :=
  ⟨_, h t ht, rfl⟩

theorem TourFrame.read_defects {p : β} {R δ a b : ℝ} {rev : Bool}
    (h : BallDefectBound F.walk F.length p R δ) (hab : a ≤ b) (hi : F.readInside rev a b)
    (hball : ∀ t ∈ Icc a b, dist p (F.readWalk rev t) ≤ R) :
    DefectOn (F.readWalk rev) a b δ := by
  cases rev
  · exact h a b (hi a ⟨le_rfl, hab⟩).1 (hi b ⟨hab, le_rfl⟩).2 hab hball
  · intro x y z hx hxy hyz hz
    have hh := h (-b) (-a) (hi b ⟨hab, le_rfl⟩).1 (hi a ⟨le_rfl, hab⟩).2
      (neg_le_neg hab) (fun u hu => by
        have h₀ := hball (-u) ⟨by linarith [hu.2], by linarith [hu.1]⟩
        simpa [TourFrame.readWalk, readTime] using h₀)
      (neg_le_neg hz) (neg_le_neg hyz) (neg_le_neg hxy) (neg_le_neg hx)
    exact (defect_reverse _ _ _).symm.trans_le hh

variable (T : LevelTree V β)

noncomputable def inward (p : V) (j : ℤ) : β → ℝ :=
  if T.right p then nodeChart F T p j else fun x => -nodeChart F T p j x

theorem inward_regular {p : V} {j : ℤ} (h : Oriented F T p j) :
    RegularAt F.walk F.length F.sites (T.point p) (scale j) (inward F T p j) := by
  unfold inward
  split
  · exact h.chart
  · exact h.chart.reflect

theorem inward_matches {p : V} {j : ℤ} (h : Oriented F T p j) (hj : j + 1 ≤ T.birth p)
    (hp : T.point p ∈ F.sites) :
    AgreeOn (inward F T p (j + 1)) (inward F T p j)
      (F.domain (T.point p) (j + 1) ∩ F.domain (T.point p) j) (30 * (ε * scale (j + 1))) := by
  have hm := nodeChart_matches F T h hj hp
  cases hsign : T.right p
  · simpa only [inward, hsign, Bool.false_eq_true, ite_false] using hm.reflect
  · simpa only [inward, hsign, ite_true] using hm

theorem inward_parent_negative {p : V} (h : Oriented F T p (T.birth p))
    (hp : ∀ q, T.point q ∈ F.sites) : inward F T p (T.birth p) (T.point (T.parent p)) < 0 := by
  have hs := birth_chart_order F T h hp
  have hc := h.chart
  rw [hc.centered] at hs
  have hε : ε * scale (T.birth p) = scale (T.birth p) / 100000000 := by unfold ε; ring
  have he := (T.edge p h.1).2.2
  have hh := scale_succ (T.birth p)
  have hd := scale_pos (T.birth p)
  have hm := F.in_domain (F.visited (hp (T.parent p))) (j := T.birth p)
    (by rw [dist_comm]; linarith [he.2.1])
  have hn := hc.chart.distinguishes hm (F.center_in_domain (hp p) _) (by linarith [he.1])
  rw [hc.centered] at hn
  cases hb : T.right p
  · simp only [inward, hb, Bool.false_eq_true, ite_false, neg_lt_zero]
    exact lt_of_le_of_ne (le_of_not_gt (fun h => Bool.false_ne_true (hb ▸ hs.mp h))) hn.symm
  · simp only [inward, hb, ite_true]
    exact hs.mpr hb

theorem nodeChart_agrees_up {p : V} {j : ℤ} {n : ℕ} (ho : Oriented F T p j)
    (hmax : j + n ≤ T.birth p) (hp : T.point p ∈ F.sites) {x y : β}
    (hx : ∀ k ∈ Icc j (j + n), x ∈ F.domain (T.point p) k)
    (hy : ∀ k ∈ Icc j (j + n), y ∈ F.domain (T.point p) k)
    (hd : 30 * (ε * scale (j + n)) < dist x y) :
    nodeChart F T p j x < nodeChart F T p j y ↔
      nodeChart F T p (j + n) x < nodeChart F T p (j + n) y := by
  induction n with
  | zero => simp
  | succ n ih =>
    let k := j + (n : ℤ)
    have hnk : j ≤ k := by dsimp [k]; omega
    have hfine : k ≤ j + (↑(n + 1) : ℤ) := by dsimp [k]; omega
    have hstep : k + 1 = j + (↑(n + 1) : ℤ) := by dsimp [k]; omega
    have hh := Oriented.up_at_site F T ho hnk (hfine.trans hmax)
    have hm := nodeChart_matches F T hh (hstep ▸ hmax) hp
    have hk : 30 * (ε * scale k) < dist x y :=
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (scale_strictMono.monotone hfine) ε_pos.le)
        (by norm_num)).trans_lt hd
    have he := ih (hfine.trans hmax)
      (fun a ha => hx a ⟨ha.1, ha.2.trans hfine⟩)
      (fun a ha => hy a ⟨ha.1, ha.2.trans hfine⟩) hk
    rw [hstep] at hm
    exact he.trans ((hm ⟨hx _ ⟨hnk.trans hfine, le_rfl⟩, hx _ ⟨hnk, hfine⟩⟩
      ⟨hy _ ⟨hnk.trans hfine, le_rfl⟩, hy _ ⟨hnk, hfine⟩⟩ hd).symm)

theorem follow_inward {p : V} {K : ℤ} {n : ℕ} (h : Oriented F T p (K - n))
    (hK : K ≤ T.birth p) (hp : T.point p ∈ F.sites) {rev : Bool} {a b m : ℝ}
    (hpass : BallPassage (F.readWalk rev) (T.point p) (8 * scale K) a b)
    (hi : F.readInside rev a b) (hm : m ∈ Icc a b)
    (hnear : dist (T.point p) (F.readWalk rev m) ≤ 2 * scale K)
    (hord : inward F T p K (F.readWalk rev a) ≤ inward F T p K (F.readWalk rev b)) :
    ∃ a' b' m', a ≤ a' ∧ b' ≤ b ∧ m' ∈ Icc a' b' ∧
      BallPassage (F.readWalk rev) (T.point p) (8 * scale (K - n)) a' b' ∧
      dist (T.point p) (F.readWalk rev m') ≤ 2 * scale (K - n) ∧
      inward F T p (K - n) (F.readWalk rev a') ≤ inward F T p (K - n) (F.readWalk rev b') := by
  induction n with
  | zero => simpa only [Nat.cast_zero, sub_zero] using ⟨a, b, m, le_rfl, le_rfl, hm, hpass, hnear, hord⟩
  | succ n ih =>
    let j := K - (n : ℤ)
    have hstep : K - ↑(n + 1) = j - 1 := by dsimp [j]; omega
    have hj : j ≤ T.birth p := (show j ≤ K by dsimp [j]; omega).trans hK
    have hj₀ : Oriented F T p (j - 1) := by rwa [← hstep]
    have hj₁ := Oriented.up_at_site F T hj₀ (by omega : j - 1 ≤ j) hj
    obtain ⟨u, v, t, hau, hvb, ht, hP, htnear, hgt⟩ := ih hj₁
    have hs := scale_pred j
    have hm := inward_matches F T hj₀ (by omega) hp
    rw [sub_add_cancel] at hm
    have hu := inward_regular F T hj₁
    have hiv := hi.mono hau hvb
    have hmem : ∀ t ∈ Icc u v, ∀ k, dist (T.point p) (F.readWalk rev t) ≤ 8 * scale k →
        F.readWalk rev t ∈ F.domain (T.point p) k := fun t ht k hd =>
      F.in_domain (F.readWalk_mem hiv ht) (by linarith [scale_pos k])
    have hd := F.read_defects hu.defects hP.ordered hiv fun t ht =>
      (hP.inside ht).trans (by linarith [scale_pos j])
    obtain ⟨u', v', m', hu', hv', hm', hP', hnear', hord'⟩ :=
      hP.matched_step (F.readWalk_continuous rev) (scale_pos j) ht htnear hu.chart
        (F.center_in_domain hp j) hu.centered (fun t ht => hmem t ht j (hP.inside ht))
        (fun t ht h => hmem t ht (j - 1) (by rwa [hs]))
        (by intro x y hx hy hd; exact hm hx hy hd) hd hgt
    rw [hstep, hs]
    exact ⟨u', v', m', hau.trans hu', hv'.trans hvb, hm', hP', hnear', hord'.le⟩

end DeterministicInsertion
