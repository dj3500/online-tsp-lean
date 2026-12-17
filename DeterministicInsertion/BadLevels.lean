module

public import DeterministicInsertion.MistakeBudget

/-! Pay for all copies below a first failed level or the largest selected mistake. -/

@[expose] public section

open Set Finset
open scoped BigOperators Classical

namespace DeterministicInsertion

variable {V β : Type*} [Fintype V] [PseudoMetricSpace β]

omit [Fintype V] in
private theorem capped_copies_weight (J : Finset ℤ) (P : Finset V) (cap : P → ℤ) :
    ∑ j ∈ J, scale j * ((P.attach.filter fun p => j ≤ cap p).image Subtype.val).card ≤
      3 * ∑ p : P, scale (cap p) := by
  have h₀ : ∑ j ∈ J, scale j * ((P.attach.filter fun p => j ≤ cap p).image Subtype.val).card ≤
      ∑ j ∈ J, ∑ p ∈ P.attach with j ≤ cap p, scale j := by
    refine sum_le_sum fun j _ => ?_
    rw [sum_const, nsmul_eq_mul, mul_comm (scale j)]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_image_le) (scale_pos j).le
  have h₁ : ∑ j ∈ J, ∑ p ∈ P.attach with j ≤ cap p, scale j =
      ∑ p ∈ P.attach, ∑ j ∈ J with j ≤ cap p, scale j := by
    simp only [sum_filter]
    exact sum_comm
  rw [h₁] at h₀
  refine h₀.trans ?_
  rw [mul_sum]
  exact sum_le_sum fun p _ => sum_scale_at_most _ (fun j hj => (mem_filter.mp hj).2)

omit [Fintype V] [PseudoMetricSpace β] in
private theorem weight_by_cap (J : Finset ℤ) (P : Finset V) (cap : P → ℤ) (hcap : ∀ p, cap p ∈ J)
    {f : P → β} (hf : Function.Injective f) :
    ∑ j ∈ J, scale j * ((P.attach.filter fun p => cap p = j).image f).card =
      ∑ p : P, scale (cap p) := by
  simp_rw [card_image_of_injective _ hf, mul_comm (scale _), ← nsmul_eq_mul, ← sum_const]
  have h (j : ℤ) : ∑ p ∈ P.attach with cap p = j, scale j =
      ∑ p ∈ P.attach with cap p = j, scale (cap p) :=
    sum_congr rfl fun p hp => congrArg scale (mem_filter.mp hp).2.symm
  simp_rw [h]
  rw [sum_fiberwise_eq_sum_filter, filter_eq_self.mpr fun p _ => hcap p]
  simp

variable (F : TourFrame β) (T : LevelTree V β)

noncomputable def badNodes (j : ℤ) : Finset V := univ.filter fun p => T.At j p ∧ ¬ Good F T p j

noncomputable def badSites (j : ℤ) : Finset β := (badNodes F T j).image T.point

theorem bad_sites_weight (lo top : ℤ) (C : ℝ)
    (hsite : ∀ p, T.point p ∈ F.sites)
    (htop : ∀ p, p ≠ T.root → T.birth p ≤ top)
    (hsc : ∀ j ∈ Finset.Icc lo top, scale j ≤ F.length)
    (Z : ℤ → Finset β)
    (hcover : ∀ j ∈ Finset.Icc lo top, ∀ z ∈ F.sites, ¬ F.Regular z j →
      ∃ a ∈ Z j, dist a z ≤ 4096 * scale j)
    (hZ : ∑ j ∈ Finset.Icc lo top, scale j * (Z j).card ≤ C * F.length) :
    ∑ j ∈ Finset.Icc lo top, scale j * (badSites F T j).card ≤
      (18 + 24 * (30 + 8193 * C)) * F.length := by
  classical
  let J := Finset.Icc lo top
  let failures := fun p : V => J.filter fun j => T.At j p ∧ ¬ F.Regular (T.point p) j
  let B : Finset V := univ.filter fun p => (failures p).Nonempty
  let capB := fun p : B => (failures p).max' (mem_filter.mp p.2).2
  have hcapB (p : B) : capB p ∈ J ∧ T.At (capB p) p ∧ ¬ F.Regular (T.point p) (capB p) :=
    mem_filter.mp (max'_mem (failures p) (mem_filter.mp p.2).2)
  let K := fun j => (B.attach.filter (fun p => capB p = j)).image (fun p : B => T.point p)
  have hsep (j : ℤ) (_ : j ∈ J) : (↑(K j) : Set β).Pairwise fun x y => (2 / 3) * scale j < dist x y := by
    intro x hx y hy hne
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hy
    have hp' := (mem_filter.mp hp).2
    have hq' := (mem_filter.mp hq).2
    exact (show (2 / 3) * scale j < scale j by linarith [scale_pos j]).trans
      (T.separated j _ _ (fun he => hne (congrArg T.point he))
        (hp' ▸ (hcapB p).2.1) (hq' ▸ (hcapB q).2.1))
  have hK := enlargement F.continuous F.nonneg (by norm_num : (1 : ℝ) ≤ 4096) F.speed J Z K
    (by intro j hj z hz
        obtain ⟨p, hp, rfl⟩ := mem_image.mp hz
        exact F.visited (hsite p))
    hsep (by intro j hj z hz
             obtain ⟨p, hp, rfl⟩ := mem_image.mp hz
             exact hcover j hj _ (hsite p) ((mem_filter.mp hp).2 ▸ (hcapB p).2.2))
    30 (by norm_num [scale])
  have hKB : ∑ p : B, scale (capB p) ≤ 8 * (30 + 8193 * C) * F.length := by
    have he := weight_by_cap J B capB (fun p => (hcapB p).1)
      (f := fun p => T.point p) (fun p q h => Subtype.ext (T.point_inj h))
    change (∑ j ∈ J, scale j * (K j).card) = _ at he
    rw [he] at hK
    norm_num at hK
    rw [Finset.attach_eq_univ] at hK
    have hZ' : ∑ j ∈ J, scale j * (Z j).card ≤ C * F.length := hZ
    have h := mul_le_mul_of_nonneg_left hZ' (by norm_num : (0 : ℝ) ≤ 8193)
    linarith
  let mistakes := fun p : V => J.filter (fun j => Mistaken F T p j)
  let M : Finset V := univ.filter fun p => (mistakes p).Nonempty
  let capM := fun p : M => (mistakes p).max' (mem_filter.mp p.2).2
  have hcapM (p : M) : capM p ∈ J ∧ Mistaken F T p (capM p) :=
    mem_filter.mp (max'_mem (mistakes p) (mem_filter.mp p.2).2)
  have hmark (p : M) : Nonempty (MistakeMark F T p (capM p)) := by
    obtain ⟨x, hx, hpx, hb, hbad⟩ := mistaken_child F T (hcapM p).2
    exact ⟨(exists_mistakeMark F T (hcapM p).2 hx hpx hb hbad hsite).choose⟩
  let sel : SelectedMarks F T := ⟨M, capM, fun p => (hcapM p).2.1,
    fun p => Classical.choice (hmark p)⟩
  have hM : ∑ p : M, scale (capM p) ≤ 5 * F.length := sel.weight_le hsite
  let copiesB := fun j => (B.attach.filter fun p => j ≤ capB p).image Subtype.val
  let copiesM := fun j => (M.attach.filter fun p => j ≤ capM p).image Subtype.val
  have hcover' (j : ℤ) (hj : j ∈ J) : badNodes F T j ⊆ {T.root} ∪ copiesB j ∪ copiesM j := by
    intro p hp
    have hnode := (mem_filter.mp hp).2
    by_cases hroot : p = T.root
    · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl (mem_singleton.mpr hroot))))
    · by_cases hor : Oriented F T p j
      · have hm : Mistaken F T p j := ⟨hor, fun hc => hnode.2 ⟨hor, hc⟩⟩
        have hmem : j ∈ mistakes p := mem_filter.mpr ⟨hj, hm⟩
        let q : M := ⟨p, mem_filter.mpr ⟨mem_univ _, j, hmem⟩⟩
        have hl : j ≤ capM q := (mistakes p).le_max' j hmem
        exact mem_union.mpr (Or.inr (mem_image.mpr ⟨q, mem_filter.mpr ⟨mem_attach _ _, hl⟩, rfl⟩))
      · have hjb : j ≤ T.birth p := hnode.1.resolve_left hroot
        obtain ⟨k, hk, hkr⟩ : ∃ k ∈ Set.Icc j (T.birth p), ¬ F.Regular (T.point p) k := by
          by_contra! h
          exact hor ⟨hroot, hjb, h⟩
        have hmem : k ∈ failures p :=
          mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hj).1.trans hk.1, hk.2.trans (htop p hroot)⟩,
            Or.inr hk.2, hkr⟩
        let q : B := ⟨p, mem_filter.mpr ⟨mem_univ _, k, hmem⟩⟩
        have hl : j ≤ capB q := hk.1.trans ((failures p).le_max' k hmem)
        exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inr
          (mem_image.mpr ⟨q, mem_filter.mpr ⟨mem_attach _ _, hl⟩, rfl⟩))))
  have hcard (j : ℤ) (hj : j ∈ J) : (badSites F T j).card ≤ 1 + (copiesB j).card + (copiesM j).card := by
    have h₀ := (card_image_le (s := badNodes F T j) (f := T.point)).trans (Finset.card_le_card (hcover' j hj))
    change (badSites F T j).card ≤ _ at h₀
    have h₁ := Finset.card_union_le ({T.root} ∪ copiesB j) (copiesM j)
    have h₂ := Finset.card_union_le {T.root} (copiesB j)
    simp only [Finset.card_singleton] at h₂
    omega
  have hsum : ∑ j ∈ J, scale j * (badSites F T j).card ≤
      ∑ j ∈ J, (scale j + scale j * (copiesB j).card + scale j * (copiesM j).card) := by
    refine sum_le_sum fun j hj => ?_
    have hc : ((badSites F T j).card : ℝ) ≤ 1 + (copiesB j).card + (copiesM j).card := by
      exact_mod_cast hcard j hj
    simpa only [mul_add, mul_one] using mul_le_mul_of_nonneg_left hc (scale_pos j).le
  have hB := capped_copies_weight J B capB
  have hMt := capped_copies_weight J M capM
  have hroot := sum_scale_bounded J F.nonneg hsc
  simp only [sum_add_distrib] at hsum
  change ∑ j ∈ J, scale j * (badSites F T j).card ≤ _
  linarith

end DeterministicInsertion
