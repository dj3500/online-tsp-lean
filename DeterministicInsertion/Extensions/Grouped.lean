module

public import DeterministicInsertion.Extensions.Precision
public import DeterministicInsertion.ExitCharges

/-! Preferred slots for several levels of the guide at once. -/

@[expose] public section

open Set
open scoped BigOperators Classical

namespace DeterministicInsertion

variable {V Y : Type*} [PseudoMetricSpace Y]

theorem LevelTree.ancestor_dist_diff (T : LevelTree V Y) {i j : ℤ} {x : V} (h : i ≤ j) (hx : T.At i x) :
    dist (T.point x) (T.point (T.ancestor i j x)) ≤ 3 * (scale j - scale i) := by
  have h' := T.climb_dist hx (j - i).toNat
  rwa [show i + ↑(j - i).toNat = j by omega] at h'

theorem LevelTree.ancestor_step (T : LevelTree V Y) {i j : ℤ} (h : i < j) (x : V) :
    T.ancestor (i + 1) j (T.up i x) = T.ancestor i j x := by
  have he := T.ancestor_climb (show i ≤ i + 1 by omega) (j - (i + 1)).toNat x
  have hh : T.ancestor i (i + 1) x = T.up i x := by
    rw [LevelTree.ancestor, show (i + 1 - i).toNat = 1 by omega]
    simp [LevelTree.climb]
  rwa [hh, show i + 1 + ↑(j - (i + 1)).toNat = j by omega] at he

namespace Extension

noncomputable def preferredCount (g : ℕ) : ℕ := ⌈12 * scale (g : ℤ)⌉₊
noncomputable def overflowCount (g : ℕ) : ℕ := ⌈2 * scale (g : ℤ)⌉₊
noncomputable def branchCount (g : ℕ) : ℕ := preferredCount g + overflowCount g

variable (T : LevelTree V Y)

def InBlock (p : V) (j i : ℤ) (x : V) : Prop :=
  T.At i x ∧ T.ancestor i j x = p

theorem InBlock.up {T : LevelTree V Y} {p x : V} {i j : ℤ} (hx : InBlock T p j i x) (h : i < j) :
    InBlock T p j (i + 1) (T.up i x) :=
  ⟨T.up_at hx.1, (T.ancestor_step h x).trans hx.2⟩

theorem InBlock.top {T : LevelTree V Y} {p x : V} {j : ℤ} (hx : InBlock T p j j x) : x = p :=
  (T.ancestor_self le_rfl hx.1).symm.trans hx.2

theorem InBlock.dist {T : LevelTree V Y} {p x : V} {i j : ℤ} (hx : InBlock T p j i x) (h : i ≤ j) :
    dist (T.point p) (T.point x) ≤ 3 * (scale j - scale i) := by
  have hd := T.ancestor_dist_diff h hx.1
  rwa [hx.2, dist_comm] at hd

noncomputable def signedDist (p x : V) : ℝ :=
  if T.key x < T.key p then -dist (T.point p) (T.point x) else dist (T.point p) (T.point x)

noncomputable def preferredSlot (g : ℕ) (j : ℤ) (p x : V) : ℕ :=
  ⌊(signedDist T p x + 3 * scale j) / (scale (j - g) / 2)⌋.toNat

theorem signedDist_abs (p x : V) : |signedDist T p x| = dist (T.point p) (T.point x) := by
  unfold signedDist
  split <;> simp [abs_of_nonneg dist_nonneg]

theorem preferredSlot_lt {g : ℕ} {j : ℤ} {p x : V} (hx : InBlock T p j (j - g) x) :
    preferredSlot T g j p x < preferredCount g := by
  have h₀ := hx.dist (show j - (g : ℤ) ≤ j by omega)
  have hr := scale_pos (j - g)
  have hab := signedDist_abs T p x
  have hlt : signedDist T p x + 3 * scale j < (12 * scale g) * (scale (j - g) / 2) := by
    have he : scale (g : ℤ) * scale (j - g) = scale j := by rw [mul_comm, ← scale_add, sub_add_cancel]
    nlinarith only [hr, h₀, hab, le_abs_self (signedDist T p x), he]
  have hc : (0 : ℤ) < (preferredCount g : ℤ) := by
    have hc := Nat.le_ceil (12 * scale (g : ℤ))
    have hp := scale_pos (g : ℤ)
    exact_mod_cast (show (0 : ℝ) < preferredCount g by change _ < (⌈12 * scale (g : ℤ)⌉₊ : ℝ); linarith)
  unfold preferredSlot
  have hf := (div_lt_iff₀ (show 0 < scale (j - g) / 2 by positivity)).mpr hlt
  have hh : (⌊(signedDist T p x + 3 * scale j) / (scale (j - g) / 2)⌋ : ℤ) <
      (preferredCount g : ℤ) := by
    apply Int.floor_lt.mpr
    push_cast
    exact hf.trans_le (Nat.le_ceil _)
  omega

def BlockOrdered (g : ℕ) (j : ℤ) (p : V) : Prop :=
  ∀ x y, InBlock T p j (j - g) x → InBlock T p j (j - g) y → T.key x < T.key y →
    preferredSlot T g j p x < preferredSlot T g j p y

variable (F : TourFrame Y)

theorem InBlock.domain_subset {p x : V} {i j : ℤ} (hx : InBlock T p j i x) (hij : i ≤ j) :
    F.domain (T.point x) i ⊆ F.domain (T.point p) j := by
  intro y hy
  refine F.in_domain hy.1 ?_
  have hd := hx.dist hij
  have ht := dist_triangle (T.point p) (T.point x) y
  have he := Metric.mem_closedBall.mp hy.2
  rw [dist_comm y (T.point x)] at he
  linarith [scale_strictMono.monotone hij]

private theorem chart_order_on_block {p : V} {k j : ℤ} (hkj : k < j)
    (hsite : ∀ q, T.point q ∈ F.sites) (hp : T.At j p)
    {f₀ : Y → ℝ} {e : ℝ} (hf : ChartOn f₀ (F.domain (T.point p) j) e)
    (he : e ≤ ε * scale k)
    (hgood : ∀ i, k < i → i ≤ j → ∀ x, InBlock T p j i x → Good F T x i) :
    ∃ f, ChartOn f (F.domain (T.point p) j) e ∧
      ∀ i, k ≤ i → i ≤ j → ∀ x y, InBlock T p j i x → InBlock T p j i y →
        f (T.point x) < f (T.point y) → T.key x < T.key y := by
  let z := T.point p
  have hpj : InBlock T p j j p := ⟨hp, T.ancestor_self le_rfl hp⟩
  have hpg := hgood j hkj le_rfl p hpj
  have hε : 0 < ε := ε_pos
  have herr (i : ℤ) : ε * scale i = scale i / 100000000 := by unfold ε; ring
  have hge {i : ℤ} (hi : k ≤ i) : e ≤ ε * scale i :=
    he.trans (mul_le_mul_of_nonneg_left (scale_strictMono.monotone hi) hε.le)
  obtain ⟨b, hb, hbd⟩ := F.radius_exists (hsite p) (scale_pos j).le
    (by linarith [hpg.1.chart.start_far, scale_pos j])
  have haD := F.center_in_domain (hsite p) j
  have hbD := F.in_domain hb (by linarith [scale_pos j, hbd])
  let f := orientTo f₀ z b (nodeChart F T p j z < nodeChart F T p j b)
  have hft : ChartOn f (F.domain z j) e := by
    unfold f orientTo
    split
    · exact hf
    · exact hf.reflect
  have htop : AgreeOn (nodeChart F T p j) f (F.domain z j) (30 * (ε * scale j)) := by
    intro x y hx hy hd
    exact hpg.1.chart.chart.agree_of_agree (hft.weaken (hge hkj.le)) ⟨haD, haD⟩ ⟨hbD,hbD⟩ ⟨hx,hx⟩ ⟨hy,hy⟩
      (mul_nonneg hε.le (scale_pos j).le)
      (by rw [hbd, herr]; linarith [scale_pos j])
      ((orientTo_order (hf.distinguishes haD hbD (by linarith [hge hkj.le, herr j, scale_pos j, hbd])) _).symm) hd
  have halign (d : ℕ) (i : ℤ) (hi : i = j - d) (hk : k < i) (x : V) (hx : InBlock T p j i x) :
      AgreeOn (nodeChart F T x i) f (F.domain (T.point x) i) (30 * (ε * scale i)) := by
    induction d generalizing i x with
    | zero =>
      simp only [Nat.cast_zero, sub_zero] at hi
      subst i
      obtain rfl := hx.top
      exact htop
    | succ d ih =>
      have hi' : i < j := by omega
      let y := T.up i x
      have hy : InBlock T p j (i + 1) y := hx.up hi'
      have hxg := hgood i hk hi'.le x hx
      have hyg := hgood (i + 1) (by omega) (by omega) y hy
      have hh := ih (i + 1) (by omega) (by omega) y hy
      obtain ⟨u, v, hv, hu, huv, hxu, hxv, horder⟩ := good_adjacent_pair F T hxg hyg hsite
      have hiU : ∀ c ∈ F.walk '' Icc 0 F.length, dist (T.point x) c ≤ scale (i + 1) →
          c ∈ F.domain (T.point x) i ∧ c ∈ F.domain (T.point y) (i + 1) := by
        intro c hc hxc
        have hR := scale_succ i
        have ht := dist_triangle (T.point y) (T.point x) c
        have hyx : dist (T.point y) (T.point x) ≤ scale (i + 1) := T.up_dist hx.1
        exact ⟨F.in_domain hc (by linarith [scale_pos i]), F.in_domain hc (by linarith [scale_pos (i + 1)])⟩
      obtain ⟨hu₁, hu₂⟩ := hiU u hu hxu
      obtain ⟨hv₁, hv₂⟩ := hiU v hv hxv
      have hround := InBlock.domain_subset T F hx hi'.le
      intro a b ha hb hab
      exact hxg.1.chart.chart.agree_of_agree (hft.weaken (hge hk.le))
        ⟨hu₁, hround hu₁⟩ ⟨hv₁, hround hv₁⟩ ⟨ha,hround ha⟩ ⟨hb,hround hb⟩
        (mul_nonneg hε.le (scale_pos i).le) (by rw [herr]; linarith [scale_pos i])
        (horder.trans (hh hu₂ hv₂ (by rw [herr]; linarith [scale_succ i, scale_pos i]))) hab
  refine ⟨f, hft, ?_⟩
  have ho (d : ℕ) (i : ℤ) (hi : i = j - d) (hki : k ≤ i) (x y : V)
      (hx : InBlock T p j i x) (hy : InBlock T p j i y)
      (hxy : f (T.point x) < f (T.point y)) : T.key x < T.key y := by
    induction d generalizing i x y with
    | zero =>
      simp only [Nat.cast_zero, sub_zero] at hi
      subst i
      rw [hx.top, hy.top] at hxy
      exact (lt_irrefl _ hxy).elim
    | succ d ih =>
      have hi' : i < j := by omega
      let x' := T.up i x
      let y' := T.up i y
      have hx' : InBlock T p j (i + 1) x' := hx.up hi'
      have hy' : InBlock T p j (i + 1) y' := hy.up hi'
      have hdom {l : ℤ} {t : V} (ht : InBlock T p j l t) (hl : l ≤ j) :
          T.point t ∈ F.domain z j :=
        InBlock.domain_subset T F ht hl (F.center_in_domain (hsite t) l)
      have hM := T.up_chart_mono hft (by linarith [hge hki, herr i, scale_pos i]) hx.1 hy.1
        (hdom hx hi'.le) (hdom hy hi'.le) (hdom hx' (by omega)) (hdom hy' (by omega)) hxy.le
      by_cases h : x' = y'
      · let l := i + 1
        have hpos : k < l := by dsimp [l]; omega
        have hpg := hgood l hpos (by dsimp [l]; omega) x' hx'
        have hsub : l - 1 = i := by dsimp [l]; omega
        have hX : T.At (l - 1) x := by rw [hsub]; exact hx.1
        have hY : T.At (l - 1) y := by rw [hsub]; exact hy.1
        have hxp : T.up (l - 1) x = x' := by rw [hsub]
        have hyp : T.up (l - 1) y = x' := by rw [hsub]; exact h.symm
        have hxD := F.in_domain (j := l) (F.visited (hsite x))
          (by linarith [T.up_dist hx.1, scale_pos l])
        have hyD := F.in_domain (p := T.point x') (j := l) (F.visited (hsite y)) (by
          have h := T.up_dist hy.1
          rw [← hyp, hsub]
          linarith [scale_pos (i + 1)])
        have hS := T.separated i x y (fun he => lt_irrefl _ (he ▸ hxy)) hx.1 hy.1
        have hmatch := halign d l (by dsimp [l]; omega) hpos x' hx'
        exact good_children_order F T hpg hsite hX hY hxp hyp
          ((hmatch hxD hyD (by dsimp [l]; rw [herr]; linarith [scale_succ i, scale_pos i])).mpr hxy)
      · have ho' : f (T.point x') < f (T.point y') :=
          lt_of_le_of_ne hM (hft.distinguishes (hdom hx' (by omega)) (hdom hy' (by omega))
            (by linarith [T.separated (i + 1) x' y' h hx'.1 hy'.1, hge (show k ≤ i + 1 by omega), herr (i + 1), scale_pos (i + 1)]))
        exact T.up_lt_lifts hx.1 hy.1 (ih (i + 1) (by omega) (by omega) x' y' hx' hy' ho')
  intro i hki hij x y hx hy hxy
  exact ho (j - i).toNat i (by omega) hki x y hx hy hxy

/-- Lemma E2.2: a fine chart and good intermediate levels force distinct,
ordered preferred slots, including the self child. -/
theorem ordered_slots (g : ℕ) (hg : 0 < g) (j : ℤ) (p : V) (hp : T.At j p)
    (hsite : ∀ p, T.point p ∈ F.sites) (hchart : ¬ ChartFailure F g j (T.point p))
    (hgood : ∀ i, j - (g : ℤ) < i → i ≤ j → ∀ x, InBlock T p j i x → Good F T x i) :
    BlockOrdered T g j p := by
  classical
  let k := j - (g : ℤ)
  let e := precision g * scale j
  have hk : k < j := by dsimp [k]; omega
  have hpow : scale (g : ℤ) ≤ (2 : ℝ) ^ g := by
    rw [scale, zpow_natCast]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have he : e ≤ ε * scale k := by
    have hs : scale j = scale k * scale (g : ℤ) := by
      rw [← scale_add]; congr 1; dsimp [k]; omega
    dsimp [e, precision]
    rw [hs]
    have h₀ := mul_le_mul_of_nonneg_left hpow (scale_pos k).le
    have he' : (ε / (2 : ℝ) ^ g) * (scale k * 2 ^ g) = ε * scale k := by
      field_simp
    exact (mul_le_mul_of_nonneg_left h₀ (div_nonneg ε_pos.le (by positivity))).trans_eq he'
  obtain ⟨f₀, hf₀⟩ := not_not.mp hchart
  obtain ⟨f, hf, ho⟩ := chart_order_on_block T F hk hsite hp hf₀ he hgood
  have hε : ε * scale k = scale k / 100000000 := by unfold ε; ring
  have hr := scale_pos k
  have hdom {x : V} (hx : InBlock T p j k x) : T.point x ∈ F.domain (T.point p) j :=
    InBlock.domain_subset T F hx hk.le (F.center_in_domain (hsite x) k)
  have hp' : InBlock T p j k p := ⟨hp.of_le hk.le, T.ancestor_self hk.le hp⟩
  have hkey {x y : V} (hx : InBlock T p j k x) (hy : InBlock T p j k y) (hxy : T.key x < T.key y) :
      f (T.point x) < f (T.point y) := by
    have hsep := T.separated k x y (fun h => lt_irrefl _ (h ▸ hxy)) hx.1 hy.1
    exact lt_of_le_of_ne (le_of_not_gt fun h =>
      (not_lt_of_ge hxy.le) (ho k le_rfl hk.le y x hy hx h))
      (hf.distinguishes (hdom hx) (hdom hy) (by linarith))
  have hap (x : V) (hx : InBlock T p j k x) :
      |signedDist T p x - (f (T.point x) - f (T.point p))| ≤ e := by
    have hb := hf (hdom hp') (hdom hx)
    unfold signedDist
    split
    · rename_i h
      rw [abs_of_nonneg (sub_nonneg.mpr (hkey hx hp' h).le)] at hb
      rw [show -dist (T.point p) (T.point x) - (f (T.point x) - f (T.point p)) =
        -(dist (T.point p) (T.point x) - (f (T.point p) - f (T.point x))) by ring, abs_neg]
      exact hb
    · rename_i h
      have h' : f (T.point p) ≤ f (T.point x) := by
        by_contra! h'
        exact h (ho k le_rfl hk.le x p hx hp' h')
      rwa [abs_of_nonpos (sub_nonpos.mpr h'), neg_sub] at hb
  intro x y hx hy hxy
  have hD := T.separated k x y (fun h => lt_irrefl _ (h ▸ hxy)) hx.1 hy.1
  have hF := (hf.bounds (hdom hx) (hdom hy)).2
  rw [abs_of_nonpos (sub_nonpos.mpr (hkey hx hy hxy).le)] at hF
  have hA := (abs_le.mp (hap x hx)).2
  have hB := (abs_le.mp (hap y hy)).1
  have hgap : scale k / 2 < signedDist T p y - signedDist T p x := by linarith
  let u := (signedDist T p x + 3 * scale j) / (scale k / 2)
  let v := (signedDist T p y + 3 * scale j) / (scale k / 2)
  have h₀ : 0 ≤ u := by
    have hD := hx.dist hk.le
    have he := signedDist_abs T p x
    exact div_nonneg (by linarith [neg_abs_le (signedDist T p x)]) (by positivity)
  have h₁ : u + 1 < v := by
    dsimp [u,v]
    have hd : 0 < scale k / 2 := by positivity
    rw [← div_self hd.ne', ← add_div]
    exact (div_lt_div_iff_of_pos_right hd).mpr (by linarith)
  have hflo : ⌊u⌋ < ⌊v⌋ := by
    have hh := Int.floor_le u
    have hv := Int.lt_floor_add_one v
    by_contra! hn
    have hn' : (⌊v⌋ : ℝ) ≤ (⌊u⌋ : ℝ) := by exact_mod_cast hn
    linarith
  have hl : 0 ≤ ⌊u⌋ := Int.floor_nonneg.mpr h₀
  exact (Int.toNat_lt_toNat (hl.trans_lt hflo)).mpr hflo

end Extension

end DeterministicInsertion
