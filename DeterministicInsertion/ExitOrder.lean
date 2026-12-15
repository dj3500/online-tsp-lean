module

public import DeterministicInsertion.Orientation

/-!
# Local and comparison orders

Comparison charts about the starting site are separate from the orientations stored
at nodes. A good parent and child determine their relative comparison sign by a
pair far enough apart for both chart errors.
-/

@[expose] public section

open Set
open scoped Classical

namespace DeterministicInsertion

variable {V β : Type*} [PseudoMetricSpace β]
variable (F : TourFrame β) (T : LevelTree V β)

theorem good_children_order {p x y : V} {j : ℤ} (hg : Good F T p j) (hsite : ∀ q, T.point q ∈ F.sites)
    (hx : T.At (j - 1) x) (hy : T.At (j - 1) y)
    (hxp : T.up (j - 1) x = p) (hyp : T.up (j - 1) y = p)
    (h : nodeChart F T p j (T.point x) < nodeChart F T p j (T.point y)) :
    T.key x < T.key y := by
  by_cases he : x = p
  · subst x
    have hn : y ≠ p := fun he => lt_irrefl _ (he ▸ h)
    obtain ⟨hr, hpa, hb⟩ := T.nonself_child hn hy hyp
    have hr' := (hg.2 y hn hy hyp).mp h
    have haddr := (T.edge y hr).2.2.2.2
    rw [hpa, hb, hr'] at haddr
    unfold LevelTree.key
    rw [haddr]
    exact parent_before_right_branch _ _ _ _
  by_cases hf : y = p
  · subst y
    obtain ⟨hr, hpa, hb⟩ := T.nonself_child he hx hxp
    have hr' : T.right x = false := Bool.eq_false_iff.mpr ((not_congr (hg.2 x he hx hxp)).mp (not_lt_of_gt h))
    have haddr := (T.edge x hr).2.2.2.2
    rw [hpa, hb, hr'] at haddr
    unfold LevelTree.key
    rw [haddr]
    exact left_branch_before_parent _ _ _ _
  obtain ⟨hxr, hxpa, hxb⟩ := T.nonself_child he hx hxp
  obtain ⟨hyr, hypa, hyb⟩ := T.nonself_child hf hy hyp
  have hxD := T.child_birth_bounds hxr hxpa hxb
  have hyD := T.child_birth_bounds hyr hypa hyb
  have hc := hg.1.chart
  have hxM := F.in_domain (F.visited (hsite x)) (by linarith [hxD.2, scale_pos j])
  have hyM := F.in_domain (F.visited (hsite y)) (by linarith [hyD.2, scale_pos j])
  have heps : ε * scale j = scale j / 100000000 := by unfold ε; ring
  have hgap : scale j - scale (j - 1) + 3 * (ε * scale j) < scale (j - 1) := by
    linarith [scale_pred j, scale_pos j]
  have hxy := T.separated (j - 1) x y (fun he => lt_irrefl _ (he ▸ h)) hx hy
  have hside := hc.chart.single_child_on_side (F.center_in_domain (hsite p) _) hxM hyM
    hgap hxD hyD hxy
  have hxs : ¬ nodeChart F T p j (T.point p) < nodeChart F T p j (T.point x) :=
    fun hx => hside ⟨fun _ => hx.trans h, fun _ => hx⟩
  have hys : nodeChart F T p j (T.point p) < nodeChart F T p j (T.point y) := by tauto
  have hxbit : T.right x = false := Bool.eq_false_iff.mpr ((not_congr (hg.2 x he hx hxp)).mp hxs)
  have hybit := (hg.2 y hf hy hyp).mp hys
  have hxaddr := (T.edge x hxr).2.2.2.2
  have hyaddr := (T.edge y hyr).2.2.2.2
  rw [hxpa, hxb, hxbit] at hxaddr
  rw [hypa, hyb, hybit] at hyaddr
  unfold LevelTree.key
  rw [hxaddr, hyaddr, List.append_assoc, List.append_assoc]
  apply List.Lex.append_left
  exact .rel (by simp [branchToken, orderToken_lt] :
    branchToken false (j - 1) (T.age x) < branchToken true (j - 1) (T.age y))

theorem good_adjacent_pair {x : V} {j : ℤ}
    (hx : Good F T x j) (hp : Good F T (T.up j x) (j + 1)) (hsite : ∀ q, T.point q ∈ F.sites) :
    ∃ a b, b ∈ F.walk '' Icc 0 F.length ∧ a ∈ F.walk '' Icc 0 F.length ∧
      scale j ≤ dist a b ∧ dist (T.point x) a ≤ scale (j + 1) ∧ dist (T.point x) b ≤ scale (j + 1) ∧
      (nodeChart F T x j a < nodeChart F T x j b ↔
        nodeChart F T (T.up j x) (j + 1) a < nodeChart F T (T.up j x) (j + 1) b) := by
  have hscale := scale_succ j
  have hpos := scale_pos j
  have hε : ε * scale (j + 1) = scale (j + 1) / 100000000 := by unfold ε; ring
  by_cases hn : T.up j x = x
  · rw [hn] at hp ⊢
    have hw := F.witness_spec (hsite x) (j := j) (by linarith [hp.1.chart.start_far])
    have ha := F.visited (hsite x)
    have hb := F.in_domain (j := j) hw.1 (by linarith [hw.2])
    have hb' := F.in_domain (j := j + 1) hw.1 (by linarith [hw.2])
    refine ⟨T.point x, F.witness (T.point x) j, hw.1, ha, hw.2.ge,
      by linarith [dist_self (T.point x)], by linarith [hw.2], ?_⟩
    exact ((nodeChart_matches F T hx.1 hp.1.2.1 (hsite x))
      ⟨F.center_in_domain (hsite x) _, F.center_in_domain (hsite x) _⟩
      ⟨hb', hb⟩ (by linarith [hw.2])).symm
  · let p := T.up j x
    have hne : x ≠ p := Ne.symm hn
    have hsub : j + 1 - 1 = j := by omega
    have hxt : T.At (j + 1 - 1) x := by rw [hsub]; exact hx.1.level
    have hup : T.up (j + 1 - 1) x = p := by rw [hsub]
    obtain ⟨hxr, hpa, hxb⟩ := T.nonself_child (j := j + 1) hne hxt hup
    have hxb' : T.birth x = j := by rwa [hsub] at hxb
    have hed := T.child_birth_bounds hxr hpa hxb
    have hh := birth_chart_order F T (p := x) (hxb'.symm ▸ hx.1) hsite
    rw [hxb', hpa] at hh
    refine ⟨T.point p, T.point x, F.visited (hsite x), F.visited (hsite p), ?_, ?_, ?_, ?_⟩
    · simpa only [hsub] using hed.1.le
    · rw [dist_comm]; exact hed.2
    · linarith [dist_self (T.point x)]
    · exact hh.trans (hp.2 x hne hxt hup).symm

noncomputable def compareUp (z : β) (j : ℤ) (base : β → ℝ) : ℕ → β → ℝ
  | 0 => base
  | n + 1 =>
    let k := j + n
    let a := F.witness z k
    orientTo (F.base z (k + 1)) z a (compareUp z j base n z < compareUp z j base n a)

theorem compareUp_regular {z : β} {j : ℤ} {base : β → ℝ} {n : ℕ}
    (hb : RegularAt F.walk F.length F.sites z (scale j) base) (h : F.Regular z (j + n)) :
    RegularAt F.walk F.length F.sites z (scale (j + n)) (compareUp F z j base n) := by
  cases n with
  | zero => simpa [compareUp] using hb
  | succ n =>
    simp only [compareUp, Nat.cast_succ, ← add_assoc]
    exact (F.base_regular (by simpa only [Nat.cast_succ, ← add_assoc] using h)).orientTo _

theorem compareUp_matches {z : β} {j : ℤ} {base : β → ℝ} {n : ℕ} (hz : z ∈ F.sites)
    (hf : RegularAt F.walk F.length F.sites z (scale (j + n)) (compareUp F z j base n))
    (hc : F.Regular z (j + n + 1)) :
    AgreeOn (compareUp F z j base n) (compareUp F z j base (n + 1))
      (F.domain z (j + n) ∩ F.domain z (j + n + 1)) (30 * (ε * scale (j + n + 1))) := by
  let k := j + (n : ℤ)
  have hs := scale_succ k
  have hr := scale_pos k
  have hε : ε * scale (k + 1) = scale (k + 1) / 100000000 := by unfold ε; ring
  have hw := F.witness_spec hz (j := k) (by linarith [hf.start_far])
  have hw₀ := F.in_domain (j := k) hw.1 (by linarith [hw.2])
  have hw₁ := F.in_domain (j := k + 1) hw.1 (by linarith [hw.2])
  have he : ε * scale k ≤ ε * scale (k + 1) :=
    mul_le_mul_of_nonneg_left (scale_strictMono.monotone (by omega)) ε_pos.le
  exact ChartOn.match_by_pair (hf.chart.weaken he) (F.base_regular hc).chart
    (mul_nonneg ε_pos.le (scale_pos _).le) ⟨F.center_in_domain hz _, F.center_in_domain hz _⟩
    ⟨hw₀, hw₁⟩ (by linarith [hw.2])

theorem agree_child_of_agree_parent {z : β} {x : V} {j : ℤ} {g h : β → ℝ}
    (hbound : dist z (T.point x) ≤ 159 * scale j)
    (hx : Good F T x j) (hp : Good F T (T.up j x) (j + 1)) (hsite : ∀ q, T.point q ∈ F.sites)
    (hg : ChartOn g (F.domain z j) (ε * scale j))
    (hm : AgreeOn g h (F.domain z j ∩ F.domain z (j + 1)) (30 * (ε * scale (j + 1))))
    (hagree : AgreeOn (nodeChart F T (T.up j x) (j + 1)) h
      (F.domain (T.point (T.up j x)) (j + 1) ∩ F.domain z (j + 1)) (30 * (ε * scale (j + 1)))) :
    AgreeOn (nodeChart F T x j) g (F.domain (T.point x) j ∩ F.domain z j) (30 * (ε * scale j)) := by
  obtain ⟨a, b, hb, ha, hab, hxa, hxb, hord⟩ := good_adjacent_pair F T hx hp hsite
  have hs := scale_succ j
  have hpos := scale_pos j
  have he : ε * scale j = scale j / 100000000 := by unfold ε; ring
  have he' : ε * scale (j + 1) = scale (j + 1) / 100000000 := by unfold ε; ring
  have hdist := T.up_dist hx.1.level
  have hu (c : β) (hc : c ∈ F.walk '' Icc 0 F.length) (hxc : dist (T.point x) c ≤ scale (j + 1)) :
      c ∈ F.domain (T.point x) j ∧ c ∈ F.domain z j ∧
      c ∈ F.domain (T.point (T.up j x)) (j + 1) ∧ c ∈ F.domain z (j + 1) := by
    have ht := dist_triangle z (T.point x) c
    have ht' := dist_triangle (T.point (T.up j x)) (T.point x) c
    exact ⟨F.in_domain hc (by linarith), F.in_domain hc (by linarith),
      F.in_domain hc (by linarith), F.in_domain hc (by linarith)⟩
  obtain ⟨ha₀, ha₁, ha₂, ha₃⟩ := hu a ha hxa
  obtain ⟨hb₀, hb₁, hb₂, hb₃⟩ := hu b hb hxb
  have hfar : 30 * (ε * scale (j + 1)) < dist a b := by linarith
  refine fun u v hu hv huv => hx.1.chart.chart.agree_of_agree hg ⟨ha₀, ha₁⟩ ⟨hb₀, hb₁⟩ hu hv
    (mul_nonneg ε_pos.le hpos.le) (by linarith) ?_ huv
  exact hord.trans ((hagree ⟨ha₂, ha₃⟩ ⟨hb₂, hb₃⟩ hfar).trans ((hm ⟨ha₁, ha₃⟩ ⟨hb₁, hb₃⟩ hfar).symm))

end DeterministicInsertion
