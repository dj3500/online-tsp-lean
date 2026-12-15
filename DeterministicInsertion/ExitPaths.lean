module

public import DeterministicInsertion.ExitOrder

/-! The three paths cannot merge while all their upper nodes are good. -/

@[expose] public section

open Set
open scoped Classical

namespace DeterministicInsertion

variable {V β : Type*} [PseudoMetricSpace β]
variable (F : TourFrame β) (T : LevelTree V β)

theorem three_paths_order {z w v : V} {j : ℤ} {n : ℕ} (hn : 0 < n)
    (hsite : ∀ p, T.point p ∈ F.sites)
    (hbase : ∀ p, (p = z ∨ p = w ∨ p = v) → T.At j p)
    (hnear : ∀ p, (p = z ∨ p = w ∨ p = v) → dist (T.point z) (T.point p) ≤ 156 * scale j)
    {g0 : β → ℝ} (hg0 : RegularAt F.walk F.length F.sites (T.point z) (scale j) g0)
    (hg : ∀ k ≤ n, F.Regular (T.point z) (j + k))
    (hord₀ : g0 (T.point z) < g0 (T.point w)) (hord₁ : g0 (T.point w) < g0 (T.point v))
    (hgood : ∀ p, (p = z ∨ p = w ∨ p = v) → ∀ k ≤ n, 0 < k →
      Good F T (T.climb j k p) (j + k))
    (hmerge : T.climb j n z = T.climb j n v) :
    (T.key z < T.key w ∧ T.key w < T.key v) ∨ (T.key v < T.key w ∧ T.key w < T.key z) := by
  let g := compareUp F (T.point z) j g0
  let A := fun k p => T.climb j k p
  let near := fun p : V => p = z ∨ p = w ∨ p = v
  have hgR (k : ℕ) (hk : k ≤ n) :=
    compareUp_regular F hg0 (hg k hk)
  have hloc (p : V) (hp : near p) (k : ℕ) :
      dist (T.point z) (T.point (A k p)) ≤ 159 * scale (j + k) := by
    have h₀ := dist_triangle (T.point z) (T.point p) (T.point (A k p))
    have h₁ := T.climb_dist (hbase p hp) k
    change dist (T.point p) (T.point (A k p)) ≤ _ at h₁
    have h₂ := scale_strictMono.monotone (show j ≤ j + (k : ℤ) by omega)
    linarith [hnear p hp, scale_pos (j + k)]
  have hdom (p : V) (hp : near p) (k l : ℕ) (hkl : k ≤ l) :
      T.point (A k p) ∈ F.domain (T.point z) (j + l) := by
    have hs := scale_strictMono.monotone (show j + (k : ℤ) ≤ j + (l : ℤ) by omega)
    exact F.in_domain (F.visited (hsite _)) (by linarith [hloc p hp k, scale_pos (j + l)])
  have hmatches (k : ℕ) (hk : k < n) :
      AgreeOn (g k) (g (k + 1)) (F.domain (T.point z) (j + k) ∩ F.domain (T.point z) (j + (k + 1 : ℕ)))
        (30 * (ε * scale (j + (k + 1 : ℕ)))) := by
    simpa only [Nat.cast_succ, ← add_assoc] using
      compareUp_matches F (hsite z) (hgR k hk.le) (by simpa only [Nat.cast_succ, ← add_assoc] using hg (k + 1) hk)
  have hmono {p q : V} (hp : near p) (hq : near q) (h0 : g0 (T.point p) ≤ g0 (T.point q))
      (k : ℕ) (hk : k ≤ n) : g k (T.point (A k p)) ≤ g k (T.point (A k q)) := by
    induction k with
    | zero => exact h0
    | succ k ih =>
      have hks : k < n := hk
      have hreg := hgR (k + 1) hk
      have he : ε * scale (j + k + 1) = scale (j + k + 1) / 100000000 := by unfold ε; ring
      have he' : 3 * (ε * scale (j + k + 1)) < scale (j + k) := by
        linarith [scale_pos (j + k), scale_succ (j + k)]
      have h₁ := ih hks.le
      have hchild : g (k + 1) (T.point (A k p)) ≤ g (k + 1) (T.point (A k q)) := by
        by_cases hn' : A k p = A k q
        · rw [hn']
        have hsep := T.separated _ _ _ hn' (T.climb_at (hbase p hp) k) (T.climb_at (hbase q hq) k)
        have hε : 30 * (ε * scale (j + (k + 1 : ℕ))) < dist (T.point (A k p)) (T.point (A k q)) := by
          rw [Nat.cast_succ, ← add_assoc]
          linarith [scale_pos (j + k), scale_succ (j + k)]
        have hne := (hgR k hks.le).chart.distinguishes (hdom p hp k k le_rfl) (hdom q hq k k le_rfl)
          (by
            have he' : ε * scale (j + k) = scale (j + k) / 100000000 := by unfold ε; ring
            linarith [scale_pos (j + k)])
        exact ((hmatches k hks ⟨hdom p hp k k le_rfl, hdom p hp k (k + 1) (by omega)⟩
          ⟨hdom q hq k k le_rfl, hdom q hq k (k + 1) (by omega)⟩ hε).mp (lt_of_le_of_ne h₁ hne)).le
      have hreg' : ChartOn (g (k + 1)) (F.domain (T.point z) (j + k + 1)) (ε * scale (j + k + 1)) := by
        have hh := hreg.chart
        change ChartOn (g (k + 1)) (F.domain (T.point z) (j + (k + 1 : ℕ)))
          (ε * scale (j + (k + 1 : ℕ))) at hh
        rwa [show j + (↑(k + 1) : ℤ) = j + k + 1 by omega] at hh
      refine T.up_chart_mono hreg' he' (T.climb_at (hbase p hp) k) (T.climb_at (hbase q hq) k)
        ?_ ?_ ?_ ?_ hchild
      · simpa only [Nat.cast_succ, ← add_assoc] using hdom p hp k (k + 1) (by omega)
      · simpa only [Nat.cast_succ, ← add_assoc] using hdom q hq k (k + 1) (by omega)
      · simpa only [A, LevelTree.climb, Nat.cast_succ, ← add_assoc] using hdom p hp (k + 1) (k + 1) le_rfl
      · simpa only [A, LevelTree.climb, Nat.cast_succ, ← add_assoc] using hdom q hq (k + 1) (k + 1) le_rfl
  have hz : near z := Or.inl rfl
  have hw : near w := Or.inr (Or.inl rfl)
  have hv : near v := Or.inr (Or.inr rfl)
  have hmerge' : A n w = A n z := by
    have h₀ := hmono hz hw hord₀.le n le_rfl
    have h₁ := hmono hw hv hord₁.le n le_rfl
    change A n z = A n v at hmerge
    rw [← hmerge] at h₁
    exact T.point_inj (by
      by_contra hne
      have hAt : (A n w) ≠ (A n z) := fun he => hne (congrArg T.point he)
      have hs := T.separated _ _ _ hAt (T.climb_at (hbase w hw) n) (T.climb_at (hbase z hz) n)
      have hd : ε * scale (j + n) < dist (T.point (A n w)) (T.point (A n z)) := by
        have he : ε * scale (j + n) = scale (j + n) / 100000000 := by unfold ε; ring
        linarith [scale_pos (j + n)]
      exact ((hgR n le_rfl).chart.distinguishes (hdom w hw n n le_rfl) (hdom z hz n n le_rfl) hd)
        (le_antisymm h₁ h₀))
  let root := A n z
  let top := j + (n : ℤ)
  have hroot := hgood z hz n le_rfl hn
  let a := T.point root
  let b := F.witness a (top - 1)
  have hwb := F.witness_spec (hsite root) (j := top - 1) (by
    have h := hroot.1.chart.start_far
    linarith [scale_pred top, scale_pos top])
  have ha₀ := F.center_in_domain (hsite root) top
  have ha₁ := hdom z hz n n le_rfl
  have hb₀ : b ∈ F.domain a top := F.in_domain hwb.1 (by linarith [hwb.2, scale_pred top, scale_pos top])
  have hb₁ : b ∈ F.domain (T.point z) top := F.in_domain hwb.1 (by
    linarith [dist_triangle (T.point z) a b, hloc z hz n, hwb.2, scale_pred top, scale_pos top])
  have hε : ε * scale top = scale top / 100000000 := by unfold ε; ring
  have hfar : 10 * (ε * scale top) < dist a b := by linarith [hwb.2, scale_pred top, scale_pos top]
  let same := (g n a < g n b ↔ nodeChart F T root top a < nodeChart F T root top b)
  let comp := fun k => if same then g k else fun x => -g k x
  have hcomp (k : ℕ) (hk : k ≤ n) : ChartOn (comp k) (F.domain (T.point z) (j + k)) (ε * scale (j + k)) := by
    dsimp only [comp]
    split
    · exact (hgR k hk).chart
    · exact (hgR k hk).chart.reflect
  have hcm (k : ℕ) (hk : k < n) :
      AgreeOn (comp k) (comp (k + 1)) (F.domain (T.point z) (j + k) ∩ F.domain (T.point z) (j + (k + 1 : ℕ)))
        (30 * (ε * scale (j + (k + 1 : ℕ)))) := by
    dsimp only [comp]
    by_cases h : same
    · simpa only [ite_eq_left h] using hmatches k hk
    · simpa only [ite_eq_right h] using (hmatches k hk).reflect
  let aligned := fun p k => AgreeOn (nodeChart F T (A k p) (j + k)) (comp k)
    (F.domain (T.point (A k p)) (j + k) ∩ F.domain (T.point z) (j + k)) (30 * (ε * scale (j + k)))
  have htop : aligned z n :=
    ChartOn.match_by_pair hroot.1.chart.chart (hgR n le_rfl).chart (mul_nonneg ε_pos.le (scale_pos top).le)
      ⟨ha₀, ha₁⟩ ⟨hb₀, hb₁⟩ hfar
  have top_eq (p : V) (hp : near p) : A n p = root := by
    rcases hp with rfl | rfl | rfl
    · rfl
    · exact hmerge'
    · exact hmerge.symm
  have halign (p : V) (hp : near p) (k : ℕ) (hk : k ≤ n) (hk₀ : 0 < k) : aligned p k := by
    have hdown (d : ℕ) (hd : d < n) : aligned p (n - d) := by
      induction d with
      | zero =>
        change aligned p n
        simpa only [aligned, top_eq p hp] using htop
      | succ d ih =>
        let k := n - (d + 1)
        have he : n - d = k + 1 := by dsimp [k]; omega
        have hk : k < n := by dsimp [k]; omega
        have hk₀ : 0 < k := by dsimp [k]; omega
        have hup := ih (by omega)
        rw [he] at hup
        have hc := agree_child_of_agree_parent F T (hloc p hp k) (hgood p hp k hk.le hk₀)
          (show Good F T (T.up (j + k) (A k p)) ((j + (k : ℤ)) + 1) by
            simpa only [A, LevelTree.climb, Nat.cast_succ, ← add_assoc] using hgood p hp (k + 1) hk (by omega))
          hsite (hcomp k hk.le)
          (by simpa only [Nat.cast_succ, ← add_assoc] using hcm k hk)
          (by simpa only [aligned, A, LevelTree.climb, Nat.cast_succ, ← add_assoc] using hup)
        exact hc
    have hh := hdown (n - k) (by omega)
    rwa [show n - (n - k) = k by omega] at hh
  have hpair (p q : V) (hp : near p) (hq : near q) (hstart : g0 (T.point p) < g0 (T.point q)) :
      if same then T.key p < T.key q else T.key q < T.key p := by
    have hex : ∃ k, A k p = A k q := ⟨n, (top_eq p hp).trans (top_eq q hq).symm⟩
    let m := Nat.find hex
    have hem : A m p = A m q := Nat.find_spec hex
    have hmn : m ≤ n := Nat.find_min' hex ((top_eq p hp).trans (top_eq q hq).symm)
    have hmp : 0 < m := by
      by_contra! h
      have hzero : m = 0 := by omega
      rw [hzero] at hem
      change p = q at hem
      exact (lt_irrefl _ (hem ▸ hstart))
    let k := m - 1
    have he : k + 1 = m := by dsimp [k]; omega
    have hk : k < n := by omega
    have hne : A k p ≠ A k q := fun h =>
      (Nat.not_lt_of_ge (Nat.find_min' hex h)) (show k < m by omega)
    have hx := T.climb_at (hbase p hp) k
    have hy := T.climb_at (hbase q hq) k
    have hsep := T.separated _ _ _ hne hx hy
    have heps : ε * scale (j + (k : ℤ)) = scale (j + k) / 100000000 := by unfold ε; ring
    have heps' : 30 * (ε * scale (j + (k + 1 : ℕ))) < dist (T.point (A k p)) (T.point (A k q)) := by
      rw [Nat.cast_succ, ← add_assoc, scale_succ]
      have he : ε * ((3 / 2) * scale (j + k)) = (3 / 2) * (ε * scale (j + k)) := by ring
      rw [he, heps]
      linarith [scale_pos (j + k)]
    have hstrict : g k (T.point (A k p)) < g k (T.point (A k q)) :=
      lt_of_le_of_ne (hmono hp hq hstart.le k hk.le)
        ((hgR k hk.le).chart.distinguishes (hdom p hp k k le_rfl) (hdom q hq k k le_rfl)
          (by linarith [scale_pos (j + k)]))
    have hglt := (hmatches k hk ⟨hdom p hp k k le_rfl, hdom p hp k (k + 1) (by omega)⟩
      ⟨hdom q hq k k le_rfl, hdom q hq k (k + 1) (by omega)⟩ heps').mp hstrict
    rw [← he] at hem
    change T.up (j + k) (A k p) = T.up (j + k) (A k q) at hem
    let y := T.up (j + k) (A k p)
    have hyg : Good F T y (j + (k + 1 : ℕ)) := hgood p hp (k + 1) (by omega) (by omega)
    have hsub : j + (k + 1 : ℕ) - 1 = j + k := by omega
    have hx' : T.At (j + (k + 1 : ℕ) - 1) (A k p) := by rw [hsub]; exact hx
    have hy' : T.At (j + (k + 1 : ℕ) - 1) (A k q) := by rw [hsub]; exact hy
    have hup : T.up (j + (k + 1 : ℕ) - 1) (A k p) = y := by rw [hsub]
    have huq : T.up (j + (k + 1 : ℕ) - 1) (A k q) = y := by rw [hsub, ← hem]
    have ha' (s : V) (hs : T.At (j + (k + 1 : ℕ) - 1) s)
        (hu : T.up (j + (k + 1 : ℕ) - 1) s = y) :
        T.point s ∈ F.domain (T.point y) (j + (k + 1 : ℕ)) := by
      have hh := T.up_dist hs
      rw [hu, sub_add_cancel] at hh
      exact F.in_domain (F.visited (hsite s)) (hh.trans (by linarith [scale_pos (j + (k + 1 : ℕ))]))
    have hmatch := halign p hp (k + 1) (by omega) (by omega)
    have hxy := hmatch ⟨ha' _ hx' hup, hdom p hp k (k + 1) (by omega)⟩
      ⟨ha' _ hy' huq, hdom q hq k (k + 1) (by omega)⟩ heps'
    by_cases hm' : same
    · rw [ite_eq_left hm']
      exact T.climb_lt_lifts (hbase p hp) (hbase q hq) k
        (good_children_order F T hyg hsite hx' hy' hup huq
          (hxy.mpr (by simpa only [comp, ite_eq_left hm'] using hglt)))
    · rw [ite_eq_right hm']
      have heps'' : 30 * (ε * scale (j + (k + 1 : ℕ))) < dist (T.point (A k q)) (T.point (A k p)) :=
        by rwa [dist_comm]
      have hqr := hmatch ⟨ha' _ hy' huq, hdom q hq k (k + 1) (by omega)⟩
        ⟨ha' _ hx' hup, hdom p hp k (k + 1) (by omega)⟩ heps''
      exact T.climb_lt_lifts (hbase q hq) (hbase p hp) k
        (good_children_order F T hyg hsite hy' hx' huq hup
          (hqr.mpr (by simpa only [comp, ite_eq_right hm', neg_lt_neg_iff] using hglt)))
  by_cases hm : same
  · exact Or.inl ⟨by simpa only [hm, ite_true] using hpair z w hz hw hord₀,
      by simpa only [hm, ite_true] using hpair w v hw hv hord₁⟩
  · exact Or.inr ⟨by simpa only [hm, ite_false] using hpair w v hw hv hord₁,
      by simpa only [hm, ite_false] using hpair z w hz hw hord₀⟩

end DeterministicInsertion
