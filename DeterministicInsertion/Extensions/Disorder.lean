module

public import DeterministicInsertion.Extensions.Grouped
public import DeterministicInsertion.Competitive

/-! Charging every child in a disordered block, not just colliding children. -/

@[expose] public section

open Set
open scoped BigOperators Classical

namespace DeterministicInsertion.Extension

noncomputable def badConstant : ℝ := 18 + 24 * (30 + 8193 * exceptionalConstant)

noncomputable def disorderConstant (g : ℕ) : ℝ :=
  8 * scale g * (30 + g + (12 * scale g + 1) * (badConstant + chartConstant 0 * (g + 1) * 2 ^ g))

variable {V Y : Type*} [Fintype V] [PseudoMetricSpace Y]

noncomputable def disorderedChildren (T : LevelTree V Y) (g : ℕ) (j : ℤ) : Finset V :=
  Finset.univ.filter fun x => T.At (j - g) x ∧ ¬ BlockOrdered T g j (T.ancestor (j - g) j x)

theorem mem_disorderedChildren {T : LevelTree V Y} {g : ℕ} {j : ℤ} {x : V} :
    x ∈ disorderedChildren T g j ↔ T.At (j - g) x ∧ ¬ BlockOrdered T g j (T.ancestor (j - g) j x) := by
  simp [disorderedChildren]

/-- Lemma E2.3. The grouped top levels can be any finite selection of
non-overlapping blocks inside the analyzed range. -/
theorem disordered_weight (F : TourFrame Y) (T : LevelTree V Y) (g : ℕ) (hg : 0 < g)
    (lo top : ℤ) (I : Finset ℤ)
    (hI : ∀ j ∈ I, lo ≤ j - (g : ℤ) ∧ j ≤ top)
    (hdis : (↑I : Set ℤ).PairwiseDisjoint (fun j => Finset.Ioc (j - (g : ℤ)) j))
    (hsite : ∀ p, T.point p ∈ F.sites)
    (htop : ∀ p, p ≠ T.root → T.birth p ≤ top)
    (hsc : ∀ j ∈ Finset.Icc lo top, scale j ≤ F.length)
    (Z : ℤ → Finset Y)
    (hnet : ∀ j ∈ Finset.Icc lo top, ∀ z ∈ F.sites, ¬ F.Regular z j →
      ∃ a ∈ Z j, dist a z ≤ 4096 * scale j)
    (hZ : ∑ j ∈ Finset.Icc lo top, scale j * (Z j).card ≤ exceptionalConstant * F.length) :
    ∑ j ∈ I, scale j * (disorderedChildren T g j).card ≤ disorderConstant g * F.length := by
  classical
  let D := fun j => (disorderedChildren T g j).image T.point
  let sharp := fun j => (Finset.univ.filter (fun p : V => T.At j p ∧ ChartFailure F g j (T.point p))).image T.point
  let bad := badSites F T
  let levels := fun j : ℤ => Finset.Ioc (j - (g : ℤ)) j
  let A := fun j => sharp j ∪ (levels j).biUnion bad
  have hg₁ : 1 ≤ scale (g : ℤ) := by
    have h := scale_strictMono.monotone (Int.natCast_nonneg g)
    simpa [scale] using h
  have hDnear (j : ℤ) (hj : j ∈ I) (y : Y) (hy : y ∈ D j) :
      ∃ a ∈ A j, dist a y ≤ 6 * scale g * scale (j - g) := by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hxt, hxno⟩ := mem_disorderedChildren.mp hx
    let k := j - (g : ℤ)
    have hk : k ≤ j := by dsimp [k]; omega
    let p := T.ancestor k j x
    have hp : T.At j p := T.ancestor_at hk hxt
    have hdist := T.ancestor_dist_diff hk hxt
    have he : scale (g : ℤ) * scale k = scale j := by
      rw [mul_comm, ← scale_add]; dsimp [k]; rw [sub_add_cancel]
    rw [mul_assoc, he]
    by_cases h : ChartFailure F g j (T.point p)
    · refine ⟨T.point p, Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr
        ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp, h⟩, rfl⟩)), ?_⟩
      rw [dist_comm]
      linarith [scale_pos k, scale_pos j]
    obtain ⟨i, hki, hij, v, hv, hvg⟩ : ∃ i, k < i ∧ i ≤ j ∧
        ∃ v, InBlock T p j i v ∧ ¬ Good F T v i := by
      by_contra! h'
      exact hxno (ordered_slots T F g hg j p hp hsite h h')
    have hmem : T.point v ∈ A j := Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr
      ⟨i, Finset.mem_Ioc.mpr ⟨hki, hij⟩, Finset.mem_image.mpr
        ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv.1, hvg⟩, rfl⟩⟩))
    have htri := dist_triangle (T.point v) (T.point p) (T.point x)
    have hvd := hv.dist hij
    rw [dist_comm (T.point p) (T.point v)] at hvd
    rw [dist_comm (T.point p) (T.point x)] at htri
    change dist (T.point x) (T.point p) ≤ _ at hdist
    exact ⟨_, hmem, by linarith [scale_pos i, scale_pos k]⟩
  have hD := shifted_enlargement F g (show 1 ≤ 6 * scale (g : ℤ) by linarith)
    I A D (by intro j hj y hy; obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hy; exact hsite x)
    (by intro j hj u hu v hv hne
        obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hu
        obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hv
        have hs := T.separated _ x y (fun he => hne (congrArg T.point he))
          (mem_disorderedChildren.mp hx).1 (mem_disorderedChildren.mp hy).1
        linarith [scale_pos (j - g)])
    hDnear (30 + g) (by
      have h : (8193 : ℝ) ≤ (1 / 16) * scale 30 := by norm_num [scale]
      push_cast
      rw [scale_add]
      linarith [mul_le_mul_of_nonneg_right h (scale_pos g).le])
  have hsharp := chart_failure_weight_variable F g 0 I sharp
    (by intro j hj y hy; obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hy; exact hsite x)
    (by intro j hj u hu v hv hne
        obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hu
        obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hv
        have hs := T.separated j x y (fun he => hne (congrArg T.point he))
          (Finset.mem_filter.mp hx).2.1 (Finset.mem_filter.mp hy).2.1
        simp only [Nat.cast_zero, sub_zero]
        linarith [scale_pos j])
    (by intro j hj y hy; obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy; exact (Finset.mem_filter.mp hx).2.2)
  have hbad := bad_sites_weight F T lo top exceptionalConstant hsite htop hsc Z hnet hZ
  change _ ≤ badConstant * F.length at hbad
  have hbn : ∑ j ∈ I, ∑ i ∈ levels j, scale i * (bad i).card ≤ badConstant * F.length := by
    rw [← Finset.sum_biUnion hdis]
    refine (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ =>
      mul_nonneg (scale_pos i).le (Nat.cast_nonneg _))).trans hbad
    intro i hi
    obtain ⟨j, hj, hij⟩ := Finset.mem_biUnion.mp hi
    have hJ := hI j hj
    have h := Finset.mem_Ioc.mp hij
    exact Finset.mem_Icc.mpr ⟨hJ.1.trans h.1.le, h.2.trans hJ.2⟩
  have hA : ∑ j ∈ I, scale j * (A j).card ≤ scale g *
      ((badConstant + chartConstant 0 * (g + 1) * 2 ^ g) * F.length) := by
    have hh : ∑ j ∈ I, scale j * (A j).card ≤ scale g *
        (∑ j ∈ I, (scale j * (sharp j).card + ∑ i ∈ levels j, scale i * (bad i).card)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj => ?_
      have hcard := (Finset.card_union_le (sharp j) ((levels j).biUnion bad)).trans
        (Nat.add_le_add_left (Finset.card_biUnion_le) _)
      have hcard' : ((A j).card : ℝ) ≤ (sharp j).card + ∑ i ∈ levels j, ((bad i).card : ℝ) := by
        exact_mod_cast hcard
      rw [mul_add, Finset.mul_sum]
      refine (mul_le_mul_of_nonneg_left hcard' (scale_pos j).le).trans ?_
      rw [mul_add, Finset.mul_sum]
      apply add_le_add
      · exact le_mul_of_one_le_left (by positivity [scale_pos j]) hg₁
      · refine Finset.sum_le_sum fun i hi => ?_
        have hji : j ≤ i + (g : ℤ) := by have := (Finset.mem_Ioc.mp hi).1; omega
        have h := scale_strictMono.monotone hji
        rw [scale_add, mul_comm (scale i)] at h
        exact (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)).trans_eq (mul_assoc _ _ _)
    refine hh.trans (mul_le_mul_of_nonneg_left ?_ (scale_pos g).le)
    rw [Finset.sum_add_distrib]
    have he : (badConstant + chartConstant 0 * ((g : ℝ) + 1) * 2 ^ g) * F.length =
      chartConstant 0 * ((g : ℝ) + 1) * 2 ^ g * F.length + badConstant * F.length := by ring
    rw [he]
    exact add_le_add hsharp hbn
  have hcoeff : 2 * (6 * scale (g : ℤ)) + 1 = 12 * scale g + 1 := by ring
  rw [hcoeff] at hD
  simp only [D, Finset.card_image_of_injective _ T.point_inj, Nat.cast_add, Nat.cast_ofNat] at hD
  refine hD.trans ?_
  let C := badConstant + chartConstant 0 * ((g : ℝ) + 1) * 2 ^ g
  have hh := mul_le_mul_of_nonneg_left hA (show 0 ≤ 12 * scale (g : ℤ) + 1 by linarith)
  change _ ≤ (12 * scale g + 1) * (scale g * (C * F.length)) at hh
  unfold disorderConstant
  change 8 * (scale g * (30 + (g : ℝ)) * F.length + (12 * scale g + 1) *
    (∑ j ∈ I, scale j * (A j).card)) ≤ 8 * scale g * (30 + g + (12 * scale g + 1) * C) * F.length
  nlinarith only [hh]

end DeterministicInsertion.Extension
