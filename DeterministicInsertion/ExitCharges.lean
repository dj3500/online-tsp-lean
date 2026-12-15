module

public import DeterministicInsertion.ExitPaths
public import DeterministicInsertion.BadLevels

/-! Every nonclosing edge exits a separated level block near a paid source. -/

@[expose] public section

open Set Finset
open scoped BigOperators Classical

namespace DeterministicInsertion

variable {V β : Type*} [PseudoMetricSpace β]

theorem exists_floor_scale {d : ℝ} (hd : 0 < d) :
    ∃ j, scale j ≤ d ∧ d < scale (j + 1) := by
  let k := roundUp d hd
  have h := roundUp_spec d hd
  by_cases he : d = scale k
  · exact ⟨k, he.ge, he ▸ scale_strictMono (by omega : k < k + 1)⟩
  · exact ⟨k - 1, h.1.le, by rw [sub_add_cancel]; exact lt_of_le_of_ne h.2 he⟩

namespace LevelTree

variable (T : LevelTree V β)

noncomputable def ancestor (lo j : ℤ) (p : V) : V :=
  T.climb lo (j - lo).toNat p

theorem ancestor_at {lo j : ℤ} {p : V} (hlo : lo ≤ j) (hp : T.At lo p) :
    T.At j (T.ancestor lo j p) := by
  have h := T.climb_at hp (j - lo).toNat
  rwa [show lo + ↑(j - lo).toNat = j by omega] at h

theorem ancestor_self {lo j : ℤ} {p : V} (hlo : lo ≤ j) (hp : T.At j p) :
    T.ancestor lo j p = p := by
  apply T.climb_self
  rwa [show lo + ↑(j - lo).toNat = j by omega]

theorem ancestor_dist {lo j : ℤ} {p : V} (hlo : lo ≤ j) (hp : T.At lo p) :
    dist (T.point p) (T.point (T.ancestor lo j p)) ≤ 3 * scale j := by
  have h := T.climb_dist hp (j - lo).toNat
  rw [show lo + ↑(j - lo).toNat = j by omega] at h
  exact h.trans (by linarith [scale_pos lo])

theorem ancestor_mono {lo j : ℤ} {p q : V} (hp : T.At lo p) (hq : T.At lo q) (h : T.key p ≤ T.key q) :
    T.key (T.ancestor lo j p) ≤ T.key (T.ancestor lo j q) :=
  T.climb_mono hp hq h _

theorem ancestor_climb {lo j : ℤ} (hlo : lo ≤ j) (n : ℕ) (p : V) :
    T.climb j n (T.ancestor lo j p) = T.ancestor lo (j + n) p := by
  let k := (j - lo).toNat
  have h := T.climb_add lo k n p
  rw [show lo + (k : ℤ) = j by dsimp [k]; omega] at h
  change T.climb j n (T.climb lo k p) = T.climb lo (j + ↑n - lo).toNat p
  rw [← show k + n = (j + ↑n - lo).toNat by dsimp [k]; omega]
  exact h

theorem ancestor_no_between {lo j : ℤ} {x y w : V} (hlo : lo ≤ j)
    (hx : T.At lo x) (hy : T.At lo y) (hw : T.At j w)
    (hn : ∀ p, ¬ (T.key x < T.key p ∧ T.key p < T.key y)) :
    ¬ (T.key (T.ancestor lo j x) < T.key w ∧ T.key w < T.key (T.ancestor lo j y)) := by
  intro h
  refine hn w ⟨lt_of_not_ge ?_, lt_of_not_ge ?_⟩
  · intro hn'
    have h' := T.ancestor_mono (j := j) (hw.of_le hlo) hx hn'
    rw [T.ancestor_self hlo hw] at h'
    exact (not_le_of_gt h.1) h'
  · intro hn'
    have h' := T.ancestor_mono (j := j) hy (hw.of_le hlo) hn'
    rw [T.ancestor_self hlo hw] at h'
    exact (not_le_of_gt h.2) h'

end LevelTree

variable [Fintype V] (F : TourFrame β) (T : LevelTree V β)

noncomputable def exitSources (J : Finset ℤ) (Z : ℤ → Finset β) (j : ℤ) : Finset β :=
  Z j ∪ badSites F T j ∪ (if j - 1 ∈ J then Z (j - 1) else ∅)

structure ExitCharge (lo top : ℤ) (Z : ℤ → Finset β) (x y : V) where
  level : ℤ
  in_range : level ∈ Finset.Icc lo top
  finer_in_range : lo ≤ level - 1
  exits : T.ancestor lo (level - 1) x ≠ T.ancestor lo (level - 1) y
  cost : dist (T.point x) (T.point y) ≤ 150 * scale level
  near : ∃ a ∈ exitSources F T (Finset.Icc lo top) Z level,
    dist a (T.point (T.ancestor lo (level - 1) x)) ≤ 5000 * scale level

theorem exists_exitCharge {lo top s : ℤ} (hlo : lo ≤ s) (hstop : s < top) {x y : V}
    (hx : T.At lo x) (hy : T.At lo y) (hloAll : ∀ p, T.At lo p)
    (hTop : ∀ p, T.At top p → p = T.root)
    (hsite : ∀ p, T.point p ∈ F.sites) (hall : ∀ z ∈ F.sites, ∃ p, T.point p = z)
    (hxy : T.key x < T.key y) (hn : ∀ p, ¬ (T.key x < T.key p ∧ T.key p < T.key y))
    (hgap₀ : 100 * scale s ≤ dist (T.point x) (T.point y))
    (hgap₁ : dist (T.point x) (T.point y) < 150 * scale s)
    (Z : ℤ → Finset β)
    (hnet : ∀ j ∈ Finset.Icc lo top, ∀ z ∈ F.sites, ¬ F.Regular z j → ∃ a ∈ Z j, dist a z ≤ 4096 * scale j) :
    Nonempty (ExitCharge F T lo top Z x y) := by
  let J := Finset.Icc lo top
  let z := T.ancestor lo s x
  let v := T.ancestor lo s y
  have hzs : T.At s z := T.ancestor_at hlo hx
  have hvs : T.At s v := T.ancestor_at hlo hy
  have hzd := T.ancestor_dist hlo hx
  have hvd := T.ancestor_dist hlo hy
  have hzv₀ : 94 * scale s ≤ dist (T.point z) (T.point v) := by
    have h := dist_triangle4 (T.point x) (T.point z) (T.point v) (T.point y)
    rw [dist_comm (T.point v) (T.point y)] at h
    linarith
  have hzv₁ : dist (T.point z) (T.point v) ≤ 156 * scale s := by
    have h := dist_triangle4 (T.point z) (T.point x) (T.point y) (T.point v)
    rw [dist_comm (T.point z) (T.point x)] at h
    linarith
  have hne : z ≠ v := by
    intro he
    rw [he, dist_self] at hzv₀
    linarith [scale_pos s]
  have hkeys := T.ancestor_mono (j := s) hx hy hxy.le
  by_cases hreg : F.Regular (T.point z) s
  · let X := T.point '' {p | T.At s p}
    have hX : X ⊆ F.walk '' Icc 0 F.length := by
      rintro _ ⟨p, _, rfl⟩
      exact F.visited (hsite p)
    have hanc : ∀ q ∈ F.sites, ∃ a ∈ X, dist q a ≤ 3 * scale s := by
      intro q hq
      obtain ⟨p, rfl⟩ := hall q hq
      exact ⟨_, ⟨T.ancestor lo s p, T.ancestor_at hlo (hloAll p), rfl⟩, T.ancestor_dist hlo (hloAll p)⟩
    have hv := F.in_domain (F.visited (hsite v)) (by linarith [scale_pos s])
    obtain ⟨f, hf⟩ := hreg
    obtain ⟨q, hq, hqd, horder⟩ := hf.middle_center F.continuous F.closed (scale_pos s)
      (F.visited (hsite z)) hv hzv₀ hX hanc
    obtain ⟨w, hws, rfl⟩ := hq
    obtain ⟨g, hg, hz_w, hw_v⟩ :
        ∃ g, RegularAt F.walk F.length F.sites (T.point z) (scale s) g ∧
          g (T.point z) < g (T.point w) ∧ g (T.point w) < g (T.point v) := by
      rcases horder with hh | hh
      · exact ⟨f, hf, hh⟩
      · exact ⟨fun p => -f p, hf.reflect, neg_lt_neg hh.2, neg_lt_neg hh.1⟩
    let near := fun p : V => p = z ∨ p = w ∨ p = v
    have hbase (p : V) (hp : near p) : T.At s p := by rcases hp with rfl | rfl | rfl <;> assumption
    have hnear (p : V) (hp : near p) : dist (T.point z) (T.point p) ≤ 156 * scale s := by
      rcases hp with rfl | rfl | rfl
      · linarith [dist_self (T.point z), scale_pos s]
      · linarith [scale_pos s]
      · exact hzv₁
    let Stop := fun k : ℕ => 0 < k ∧ (¬ F.Regular (T.point z) (s + k) ∨
      ∃ p, near p ∧ ¬ Good F T (T.climb s k p) (s + k))
    have hex : ∃ k, Stop k := by
      let n := (top - s).toNat
      have he : s + (n : ℤ) = top := by dsimp [n]; omega
      have hn : 0 < n := by dsimp [n]; omega
      have ht := T.climb_at hzs n
      rw [he] at ht
      have hr := hTop _ ht
      exact ⟨n, hn, Or.inr ⟨z, Or.inl rfl, fun hh => hh.1.1 hr⟩⟩
    let k := Nat.find hex
    have hStop := Nat.find_spec hex
    change Stop k at hStop
    have hk : 0 < k := hStop.1
    have htop : s + (k : ℤ) ≤ top := by
      let n := (top - s).toNat
      have he : s + (n : ℤ) = top := by dsimp [n]; omega
      have ht := T.climb_at hzs n
      rw [he] at ht
      have hn : Stop n := ⟨by dsimp [n]; omega, Or.inr
        ⟨z, Or.inl rfl, fun h => h.1.1 (hTop _ ht)⟩⟩
      have h := Nat.find_min' hex hn
      omega
    have hprior (i : ℕ) (hi : i < k) : ¬ Stop i := fun h =>
      (not_le_of_gt hi) (Nat.find_min' hex h)
    let m := k - 1
    have hm : m + 1 = k := by dsimp [m]; omega
    have hdifferent : T.climb s m z ≠ T.climb s m v := by
      intro hmerge
      by_cases hm0 : m = 0
      · exact hne (by simpa only [hm0, LevelTree.climb] using hmerge)
      have hReg (i : ℕ) (hi : i ≤ m) : F.Regular (T.point z) (s + i) := by
        by_cases h0 : i = 0
        · simpa only [h0, Nat.cast_zero, add_zero] using (show F.Regular (T.point z) s from ⟨f, hf⟩)
        · exact not_not.mp fun h => hprior i (by omega) ⟨by omega, Or.inl h⟩
      have hGood (p : V) (hp : near p) (i : ℕ) (hi : i ≤ m) (hi0 : 0 < i) :
          Good F T (T.climb s i p) (s + i) :=
        not_not.mp fun h => hprior i (by omega) ⟨hi0, Or.inr ⟨p, hp, h⟩⟩
      rcases three_paths_order F T (by omega : 0 < m) hsite hbase hnear hg hReg hz_w hw_v hGood hmerge with h | h
      · exact T.ancestor_no_between hlo hx hy hws hn h
      · exact (not_lt_of_ge hkeys) (h.1.trans h.2)
    let j := s + (k : ℤ)
    have hj : j ∈ J := mem_Icc.mpr ⟨by dsimp [j]; omega, htop⟩
    have hpred : j - 1 = s + (m : ℤ) := by dsimp [j]; omega
    have hea : T.ancestor lo (j - 1) x = T.climb s m z := by rw [hpred, T.ancestor_climb hlo]
    have heb : T.ancestor lo (j - 1) y = T.climb s m v := by rw [hpred, T.ancestor_climb hlo]
    have hs : scale s ≤ scale j := scale_strictMono.monotone (by dsimp [j]; omega)
    have hfiner : lo ≤ j - 1 := by rw [hpred]; omega
    refine ⟨⟨j, hj, hfiner, ?_, by linarith, ?_⟩⟩
    · rwa [hea, heb]
    · have hq : dist (T.point z) (T.point (T.ancestor lo (j - 1) x)) ≤ 3 * scale (j - 1) := by
        rw [hea, hpred]
        linarith [T.climb_dist hzs m, scale_pos s]
      have hjr : scale (j - 1) ≤ scale j := scale_strictMono.monotone (by omega)
      rcases hStop.2 with hb | ⟨p, hp, hb⟩
      · obtain ⟨a, ha, had⟩ := hnet j hj _ (hsite z) hb
        exact ⟨a, Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl ha))),
          by linarith [dist_triangle a (T.point z) (T.point (T.ancestor lo (j - 1) x)), scale_pos j]⟩
      · let a := T.climb s k p
        have ha : T.point a ∈ badSites F T j :=
          Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            T.climb_at (hbase p hp) k, hb⟩, rfl⟩
        have hdist : dist (T.point z) (T.point a) ≤ 159 * scale j := by
          have h := dist_triangle (T.point z) (T.point p) (T.point a)
          linarith [hnear p hp, T.climb_dist (hbase p hp) k]
        have h' := dist_triangle (T.point a) (T.point z) (T.point (T.ancestor lo (j - 1) x))
        rw [dist_comm (T.point a) (T.point z)] at h'
        exact ⟨T.point a, Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr ha))),
          by linarith [scale_pos j]⟩
  · let j := s + 1
    have hj : j ∈ J := Finset.mem_Icc.mpr ⟨by dsimp [j]; omega, by dsimp [j]; omega⟩
    have hs : s ∈ J := Finset.mem_Icc.mpr ⟨hlo, hstop.le⟩
    have hj' : j - 1 = s := by dsimp [j]; omega
    obtain ⟨a, ha, had⟩ := hnet s hs _ (hsite z) hreg
    refine ⟨⟨j, hj, by simpa only [hj'] using hlo, ?_, ?_, ?_⟩⟩
    · rwa [hj']
    · linarith [scale_succ s, scale_pos s]
    · refine ⟨a, ?_, ?_⟩
      · refine Finset.mem_union.mpr (Or.inr ?_)
        rw [hj', ite_eq_left (show s ∈ Finset.Icc lo top from hs)]
        exact ha
      · rw [hj']
        exact had.trans (by linarith [scale_succ s, scale_pos s])

end DeterministicInsertion
