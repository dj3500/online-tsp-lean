module

public import DeterministicInsertion.ExitCharges
public import DeterministicInsertion.RecordedTree

/-! The unconditional constant-competitive estimate on each distinct prefix. -/

@[expose] public section

open Set Finset
open scoped BigOperators Classical

namespace DeterministicInsertion

noncomputable def exceptionalConstant : ℝ := 3 + 18903 / ε

noncomputable def sourceConstant : ℝ :=
  (5 / 2) * exceptionalConstant + (18 + 24 * (30 + 8193 * exceptionalConstant))

noncomputable def competitiveConstant : ℝ := 1200 * (30 + 10001 * sourceConstant) + 1 / 2

theorem competitiveConstant_pos : 0 < competitiveConstant := by
  norm_num [competitiveConstant, sourceConstant, exceptionalConstant, ε]

variable {V β : Type*} [Fintype V] [PseudoMetricSpace β]

omit [PseudoMetricSpace β] in
/-- Lemma `lem:geometric` (Geometric sums), part (d), for the weights `a_j = |Z j|`
(`sum_scale_shifted_weight`). -/
private theorem shifted_source_weight (J : Finset ℤ) (Z : ℤ → Finset β) :
    ∑ j ∈ J, scale j * (if j - 1 ∈ J then Z (j - 1) else ∅).card ≤
      (3 / 2) * ∑ j ∈ J, scale j * (Z j).card := by
  classical
  calc
    _ = ∑ j ∈ J.filter (fun j => j - 1 ∈ J), scale j * (Z (j - 1)).card := by
      rw [sum_filter]
      exact sum_congr rfl fun j _ => by by_cases h : j - 1 ∈ J <;> simp [h]
    _ ≤ _ := sum_scale_shifted_weight J (fun j => ((Z j).card : ℝ)) fun _ _ => Nat.cast_nonneg _

theorem exit_sources_weight (F : TourFrame β) (T : LevelTree V β) (lo top : ℤ)
    (hsite : ∀ p, T.point p ∈ F.sites)
    (htop : ∀ p, p ≠ T.root → T.birth p ≤ top)
    (hsc : ∀ j ∈ Finset.Icc lo top, scale j ≤ F.length)
    (Z : ℤ → Finset β)
    (hcover : ∀ j ∈ Finset.Icc lo top, ∀ z ∈ F.sites, ¬ F.Regular z j →
      ∃ a ∈ Z j, dist a z ≤ 4096 * scale j)
    (hZ : ∑ j ∈ Finset.Icc lo top, scale j * (Z j).card ≤ exceptionalConstant * F.length) :
    ∑ j ∈ Finset.Icc lo top, scale j * (exitSources F T (Finset.Icc lo top) Z j).card ≤
      sourceConstant * F.length := by
  let J := Finset.Icc lo top
  let A := exitSources F T J Z
  have hD := bad_sites_weight F T lo top exceptionalConstant hsite htop hsc Z hcover hZ
  have hshift := shifted_source_weight J Z
  have hs : ∑ j ∈ J, scale j * (A j).card ≤
      ∑ j ∈ J, (scale j * (Z j).card + scale j * (badSites F T j).card +
        scale j * (if j - 1 ∈ J then Z (j - 1) else ∅).card) := by
    refine sum_le_sum fun j _ => ?_
    have hc : (A j).card ≤ (Z j).card + (badSites F T j).card +
        (if j - 1 ∈ J then Z (j - 1) else ∅).card := by
      exact (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    have hc' : ((A j).card : ℝ) ≤ (Z j).card + (badSites F T j).card +
        (if j - 1 ∈ J then Z (j - 1) else ∅).card := by exact_mod_cast hc
    simpa only [mul_add] using mul_le_mul_of_nonneg_left hc' (scale_pos j).le
  simp only [sum_add_distrib] at hs
  unfold sourceConstant
  exact hs.trans (by linarith)

theorem frame_cycle_competitive (F : TourFrame β) (T : LevelTree V β)
    (hsite : ∀ p, T.point p ∈ F.sites) (hall : ∀ z ∈ F.sites, ∃ p, T.point p = z)
    (Z : ℤ → Finset β)
    (hcover : ∀ j, ∀ z ∈ F.sites, ¬ F.Regular z j → ∃ a ∈ Z j, dist a z ≤ 4096 * scale j)
    (hZ : ∀ J : Finset ℤ, (∀ j ∈ J, scale j ≤ F.length) →
      ∑ j ∈ J, scale j * (Z j).card ≤ exceptionalConstant * F.length)
    {n : ℕ} (p : Fin (n + 1) → V) (hsurj : Function.Surjective p)
    (ho : ∀ i j, i < j → T.key (p i) < T.key (p j)) :
    cycleLength (T.point ∘ p) ≤ competitiveConstant * F.length := by
  classical
  cases n with
  | zero => simp [cycleLength, mul_nonneg competitiveConstant_pos.le F.nonneg]
  | succ n =>
    let m : ℕ := n + 1
    change cycleLength (n := m) (T.point ∘ p) ≤ _
    have hvisit (q : V) := F.visited (hsite q)
    have hdiam (a b : V) : dist (T.point a) (T.point b) ≤ F.length / 2 :=
      closed_walk_diameter F.closed F.speed (hvisit a) (hvisit b)
    have hpos (i : Fin m) : 0 < dist (T.point (p i.castSucc)) (T.point (p i.succ)) := by
      have h := ho i.castSucc i.succ (by change i.val < i.val + 1; omega)
      have hne : p i.castSucc ≠ p i.succ := fun he => lt_irrefl _ (he ▸ h)
      exact (scale_pos _).trans (T.separated (min (T.birth (p i.castSucc)) (T.birth (p i.succ)))
        _ _ hne (Or.inr (min_le_left _ _)) (Or.inr (min_le_right _ _)))
    have hL : 0 < F.length := by
      let i : Fin m := ⟨0, by dsimp [m]; omega⟩
      linarith [hpos i, hdiam (p i.castSucc) (p i.succ)]
    obtain ⟨top, htop₀, htop₁⟩ := exists_floor_scale hL
    have htop : ∀ q, q ≠ T.root → T.birth q < top := by
      intro q hq
      have he := (T.edge q hq).2.2.1
      have hh := hdiam (T.parent q) q
      have ht := scale_succ top
      by_contra! h
      linarith [scale_strictMono.monotone h, scale_pos top]
    have hAtTop (q : V) (hq : T.At top q) : q = T.root := by
      rcases hq with h | h
      · exact h
      · by_contra hr
        exact (not_le_of_gt (htop q hr)) h
    have hes (i : Fin m) : ∃ j, 100 * scale j ≤ dist (T.point (p i.castSucc)) (T.point (p i.succ)) ∧
        dist (T.point (p i.castSucc)) (T.point (p i.succ)) < 150 * scale j := by
      obtain ⟨j, h₀, h₁⟩ := exists_floor_scale (div_pos (hpos i) (by norm_num : (0 : ℝ) < 100))
      exact ⟨j, by linarith, by linarith [scale_succ j]⟩
    choose s hs₀ hs₁ using hes
    let floorSet : Finset ℤ := (Finset.univ.image T.birth) ∪ (Finset.univ.image s)
    have hfloor : floorSet.Nonempty := ⟨T.birth T.root, mem_union.mpr (Or.inl (mem_image_of_mem _ (mem_univ _)))⟩
    let lo := floorSet.min' hfloor
    have hlo (i : Fin m) : lo ≤ s i := floorSet.min'_le _ (mem_union.mpr (Or.inr (mem_image_of_mem _ (mem_univ _))))
    have hloAll (q : V) : T.At lo q :=
      Or.inr (floorSet.min'_le _ (mem_union.mpr (Or.inl (mem_image_of_mem _ (mem_univ _)))))
    have hsTop (i : Fin m) : s i < top := by
      by_contra! h
      linarith [scale_strictMono.monotone h, scale_pos top, hdiam (p i.castSucc) (p i.succ), hs₀ i,
        htop₁, scale_succ top]
    let J := Finset.Icc lo top
    have hJ (j : ℤ) (hj : j ∈ J) : scale j ≤ F.length :=
      (scale_strictMono.monotone (mem_Icc.mp hj).2).trans htop₀
    have hmono (i k : Fin (m + 1)) (h : i ≤ k) : T.key (p i) ≤ T.key (p k) := by
      rcases h.eq_or_lt with rfl | h
      · exact le_rfl
      · exact (ho _ _ h).le
    have hn (i : Fin m) (q : V) : ¬ (T.key (p i.castSucc) < T.key q ∧ T.key q < T.key (p i.succ)) := by
      obtain ⟨k, rfl⟩ := hsurj q
      intro h
      by_cases hk : k ≤ i.castSucc
      · exact (not_le_of_gt h.1) (hmono _ _ hk)
      · have hk' : i.succ ≤ k := by
          change ¬ k.val ≤ i.val at hk
          change i.val + 1 ≤ k.val
          omega
        exact (not_le_of_gt h.2) (hmono _ _ hk')
    let A := exitSources F T J Z
    let charge := fun i : Fin m => Classical.choice
      (exists_exitCharge F T (hlo i) (hsTop i) (hloAll _) (hloAll _) hloAll hAtTop hsite hall
        (ho _ _ (by change i.val < i.val + 1; omega)) (hn i) (hs₀ i) (hs₁ i) Z
        (fun j _ z hz hr => hcover j z hz hr))
    let dest : Fin m → (Σ _ : ℤ, β) := fun i =>
      ⟨(charge i).level, T.point (T.ancestor lo ((charge i).level - 1) (p i.castSucc))⟩
    let U := fun j => (univ.filter fun i : Fin m => (charge i).level = j).image (fun i => (dest i).2)
    have hdest (i : Fin m) : (dest i).1 ∈ J ∧ (dest i).2 ∈ U (dest i).1 :=
      ⟨(charge i).in_range, mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩⟩
    have hinj : Function.Injective dest := by
      have hne (i k : Fin m) (hik : i < k) : dest i ≠ dest k := by
        intro he
        let j := (charge i).level - 1
        have hlevel : (charge i).level = (charge k).level := congrArg Sigma.fst he
        have h₀ := congrArg (fun q : (Σ _ : ℤ, β) => q.2) he
        change T.point (T.ancestor lo ((charge i).level - 1) (p i.castSucc)) =
          T.point (T.ancestor lo ((charge k).level - 1) (p k.castSucc)) at h₀
        rw [← hlevel] at h₀
        have h₁ := T.ancestor_mono (j := j) (hloAll (p i.castSucc)) (hloAll (p i.succ))
          (hmono _ _ (by change i.val ≤ i.val + 1; omega))
        have h₂ : T.key (T.ancestor lo j (p i.castSucc)) < T.key (T.ancestor lo j (p i.succ)) :=
          lt_of_le_of_ne h₁ (fun he => (charge i).exits (T.key_inj he))
        have h₃ := T.ancestor_mono (j := j) (hloAll (p i.succ)) (hloAll (p k.castSucc))
          (hmono _ _ (by change i.val + 1 ≤ k.val; exact hik))
        exact (ne_of_lt (h₂.trans_le h₃)) (congrArg T.key (T.point_inj h₀))
      intro i k he
      rcases lt_trichotomy i k with h | h | h
      · exact (hne _ _ h he).elim
      · exact h
      · exact (hne _ _ h he.symm).elim
    have hU (j : ℤ) {z : β} (hz : z ∈ U j) :
        ∃ i : Fin m, (charge i).level = j ∧ (dest i).2 = z := by
      obtain ⟨i, hi, he⟩ := mem_image.mp hz
      exact ⟨i, (mem_filter.mp hi).2, he⟩
    have hUb (j : ℤ) (hj : j ∈ J) (z : β) (hz : z ∈ U j) : z ∈ F.walk '' Icc 0 F.length := by
      obtain ⟨i, _, rfl⟩ := hU j hz
      exact hvisit _
    have hsep (j : ℤ) (hj : j ∈ J) :
        (↑(U j) : Set β).Pairwise fun z w => (2 / 3) * scale j < dist z w := by
      intro z hz w hw hne
      obtain ⟨i, hi, rfl⟩ := hU j hz
      obtain ⟨k, hk, rfl⟩ := hU j hw
      have hl := (charge i).finer_in_range
      rw [hi] at hl
      change (2 / 3) * scale j < dist (T.point (T.ancestor lo ((charge i).level - 1) (p i.castSucc)))
        (T.point (T.ancestor lo ((charge k).level - 1) (p k.castSucc)))
      rw [hi, hk, ← scale_pred]
      exact T.separated _ _ _ (by intro h; exact hne (by simpa only [dest, hi, hk] using congrArg T.point h))
        (T.ancestor_at hl (hloAll _)) (T.ancestor_at hl (hloAll _))
    have hnear (j : ℤ) (_ : j ∈ J) (z : β) (hz : z ∈ U j) : ∃ a ∈ A j, dist a z ≤ 5000 * scale j := by
      obtain ⟨i, hi, rfl⟩ := hU j hz
      simpa only [dest, hi, A] using (charge i).near
    have hb := exit_sources_weight F T lo top hsite (fun q hq => (htop q hq).le) hJ Z
      (fun j _ z hz hr => hcover j z hz hr) (hZ J hJ)
    have hk : (2 * (5000 : ℝ) + 1) ≤ (1 / 16) * scale 30 := by norm_num [scale]
    have hfinal := competitive_of_exit_packets F.continuous F.nonneg (by norm_num) F.closed F.speed
      (T.point ∘ p) (fun i => hvisit _) J A U dest hinj hdest (fun i => (charge i).cost)
      hUb hsep hnear hb 30 hk
    simpa only [competitiveConstant, Nat.cast_ofNat, show (2 : ℝ) * 5000 + 1 = 10001 by norm_num]
      using hfinal

/-- **Corollary `cor:exc-nets` (Exceptional nets).** For every level `j` there is a set `Z j` of
sites that are exceptional (not regular) at level `j`, such that (a) every site that is exceptional
at level `j` is within distance `4096 r_j` of some point of `Z j`, and (b)
`∑_{j ∈ J} r_j |Z j| ≤ C_exc L` for every finite set `J` of levels with `r_j ≤ L` for all `j ∈ J`.
Here `Z j` is a `4096 r_j`-separated net of the exceptional sites of level `j`
(`exists_separated_net`), and (b) follows from Theorem `thm:exceptional` (Exceptional sites are
rare, `nonregular_separated_weight`). -/
theorem OfflineTour.exceptional_nets {α : Type*} [PseudoMetricSpace α] {S : Finset α}
    (P : OfflineTour S) :
    ∃ Z : ℤ → Finset (S → ℝ),
      (∀ j, ∀ z ∈ Z j, z ∈ P.frame.sites ∧ ¬ P.frame.Regular z j) ∧
      (∀ j, ∀ z ∈ P.frame.sites, ¬ P.frame.Regular z j → ∃ a ∈ Z j, dist a z ≤ 4096 * scale j) ∧
      ∀ J : Finset ℤ, (∀ j ∈ J, scale j ≤ P.frame.length) →
        ∑ j ∈ J, scale j * (Z j).card ≤ exceptionalConstant * P.frame.length := by
  classical
  let bad := fun j => P.sites.filter (fun z => ¬ P.Regular z (scale j))
  have hn (j : ℤ) := exists_separated_net (bad j) (by linarith [scale_pos j] : 0 ≤ 4096 * scale j)
  choose Z hZ hsep hcover using hn
  have hm (j : ℤ) (z) (hz : z ∈ Z j) := mem_filter.mp (hZ j hz)
  refine ⟨Z, hm, fun j z hz hr => hcover j z (mem_filter.mpr ⟨hz, hr⟩), ?_⟩
  intro J hJ
  exact P.nonregular_separated_weight J Z hJ (fun j _ z hz => (hm j z hz).1)
    (fun j _ => hsep j) (fun j _ z hz => (hm j z hz).2)

end DeterministicInsertion
