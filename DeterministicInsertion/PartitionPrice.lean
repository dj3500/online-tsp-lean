module

public import DeterministicInsertion.ChartFailures

/-!
# Time partition prices

A finite set of legal time intervals is admissible if it contains a directed path
from zero to the walk length. Intervals have nonnegative cost, so deleting the edges
off that path cannot increase the infimum. This representation allows disjoint
subpaths of a fine partition to be replaced simultaneously.
-/

@[expose] public section

open Set Finset
open scoped BigOperators

namespace DeterministicInsertion

variable {α : Type*} [PseudoMetricSpace α]

def LegalInterval (γ : ℝ → α) (s : ℝ) (e : ℝ × ℝ) : Prop :=
  e.1 < e.2 ∧ ∀ x ∈ Icc e.1 e.2, ∀ y ∈ Icc e.1 e.2, dist (γ x) (γ y) ≤ s

def PartitionCover (γ : ℝ → α) (L s : ℝ) (E : Finset (ℝ × ℝ)) : Prop :=
  (∀ e ∈ E, LegalInterval γ s e) ∧ Relation.ReflTransGen (fun a b => (a, b) ∈ E) 0 L

noncomputable def intervalCost (γ : ℝ → α) (e : ℝ × ℝ) : ℝ := dist (γ e.1) (γ e.2)

def partitionCosts (γ : ℝ → α) (L s : ℝ) : Set ℝ :=
  {w | ∃ E, PartitionCover γ L s E ∧ ∑ e ∈ E, intervalCost γ e = w}

noncomputable def partitionPrice (γ : ℝ → α) (L s : ℝ) : ℝ :=
  sInf (partitionCosts γ L s)

theorem partitionCosts_nonneg {γ : ℝ → α} {L s w : ℝ} (h : w ∈ partitionCosts γ L s) :
    0 ≤ w := by
  obtain ⟨E, _, rfl⟩ := h
  exact sum_nonneg fun _ _ => dist_nonneg

theorem PartitionCover.price_le {γ : ℝ → α} {L s : ℝ} {E : Finset (ℝ × ℝ)}
    (h : PartitionCover γ L s E) : partitionPrice γ L s ≤ ∑ e ∈ E, intervalCost γ e :=
  csInf_le ⟨0, fun _ hw => partitionCosts_nonneg hw⟩ ⟨E, h, rfl⟩

theorem partitionPrice_antitone {γ : ℝ → α} {L s t : ℝ} (hst : s ≤ t)
    (hne : (partitionCosts γ L s).Nonempty) : partitionPrice γ L t ≤ partitionPrice γ L s := by
  apply le_csInf hne
  rintro _ ⟨E, hE, rfl⟩
  exact PartitionCover.price_le
    ⟨fun e he => ⟨(hE.1 e he).1, fun a ha b hb => ((hE.1 e he).2 a ha b hb).trans hst⟩, hE.2⟩

theorem walk_partitionPrices (γ : ℝ → α) {L : ℝ} (hL : 0 ≤ L)
    (hγ : ∀ a ∈ Icc (0 : ℝ) L, ∀ b ∈ Icc (0 : ℝ) L, dist (γ a) (γ b) ≤ |a - b|) :
    (∀ s > 0, (partitionCosts γ L s).Nonempty) ∧
      (∀ s > 0, 0 ≤ partitionPrice γ L s ∧ partitionPrice γ L s ≤ L) ∧
      AntitoneOn (partitionPrice γ L) (Ioi 0) := by
  classical
  have hw (s : ℝ) (hs : 0 < s) : ∃ w ∈ partitionCosts γ L s, w ≤ L := by
    rcases hL.eq_or_lt with hL | hL
    · subst L
      exact ⟨0, ⟨∅, ⟨by simp, .refl⟩, by simp⟩, le_rfl⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (L / s)
    have hn' : 0 < (n : ℝ) := (div_pos hL hs).trans hn
    let d := L / n
    have hd : 0 < d := div_pos hL hn'
    have hds : d ≤ s := (div_le_iff₀ hn').mpr (by linarith [(div_lt_iff₀ hs).mp hn])
    have hend : (n : ℝ) * d = L := by dsimp [d]; field_simp
    let edge := fun i : ℕ => ((i : ℝ) * d, ((i : ℝ) + 1) * d)
    let E := (range n).image edge
    have hlegal (i : ℕ) (hi : i < n) : LegalInterval γ s (edge i) := by
      have h₀ : 0 ≤ (edge i).1 := mul_nonneg (Nat.cast_nonneg _) hd.le
      have h₁ : (edge i).2 ≤ L := by
        have hcast : (i : ℝ) + 1 ≤ n := by exact_mod_cast hi
        exact (mul_le_mul_of_nonneg_right hcast hd.le).trans_eq hend
      refine ⟨by dsimp [edge]; linarith, fun a ha b hb => ?_⟩
      refine (hγ a ⟨h₀.trans ha.1, ha.2.trans h₁⟩ b ⟨h₀.trans hb.1, hb.2.trans h₁⟩).trans ?_
      have hₐ := ha.1
      have h_b := ha.2
      have h_c := hb.1
      have h_d := hb.2
      dsimp [edge] at hₐ h_b h_c h_d
      exact (abs_le.mpr ⟨by linarith, by linarith⟩ : |a - b| ≤ d).trans hds
    have hp (k : ℕ) (hk : k ≤ n) :
        Relation.ReflTransGen (fun a b => (a, b) ∈ E) 0 ((k : ℝ) * d) := by
      induction k with
      | zero => simpa using (Relation.ReflTransGen.refl : Relation.ReflTransGen _ (0 : ℝ) 0)
      | succ k ih =>
        rw [Nat.cast_succ]
        exact (ih (Nat.le_of_succ_le hk)).tail
          (mem_image.mpr ⟨k, mem_range.mpr hk, rfl⟩)
    have hE : PartitionCover γ L s E :=
      ⟨fun _ he => by obtain ⟨i, hi, rfl⟩ := mem_image.mp he; exact hlegal i (mem_range.mp hi),
        hend ▸ hp n le_rfl⟩
    refine ⟨_, ⟨E, hE, rfl⟩, ?_⟩
    calc
      _ ≤ ∑ i ∈ range n, intervalCost γ (edge i) :=
        sum_image_le_of_nonneg fun _ _ => dist_nonneg
      _ ≤ ∑ _ ∈ range n, d := sum_le_sum fun i hi => by
        have hcast : (i : ℝ) + 1 ≤ n := by exact_mod_cast (mem_range.mp hi)
        have ht₀ : 0 ≤ (i : ℝ) * d := mul_nonneg (Nat.cast_nonneg _) hd.le
        have ht₁ : ((i : ℝ) + 1) * d ≤ L := (mul_le_mul_of_nonneg_right hcast hd.le).trans_eq hend
        have hlt : (i : ℝ) * d ≤ ((i : ℝ) + 1) * d := by linarith
        have h := hγ _ ⟨ht₀, hlt.trans ht₁⟩ _ ⟨ht₀.trans hlt, ht₁⟩
        rw [abs_of_nonpos (sub_nonpos.mpr hlt)] at h
        dsimp [intervalCost, edge]
        linarith
      _ = L := by simpa using hend
  refine ⟨fun s hs => (hw s hs).imp fun _ h => h.1, ?_, ?_⟩
  · intro s hs
    obtain ⟨w, hw, hwl⟩ := hw s hs
    exact ⟨le_csInf ⟨w, hw⟩ fun _ h => partitionCosts_nonneg h,
      (csInf_le ⟨0, fun _ h => partitionCosts_nonneg h⟩ hw).trans hwl⟩
  · intro s hs t _ hst
    exact partitionPrice_antitone hst ((hw s hs).imp fun _ h => h.1)

structure TimeMesh (E : Finset (ℝ × ℝ)) (L : ℝ) where
  n : ℕ
  time : ℕ → ℝ
  start : time 0 = 0
  finish : time n = L
  mem : ∀ i < n, (time i, time (i + 1)) ∈ E

theorem exists_timeMesh {E : Finset (ℝ × ℝ)} {L : ℝ}
    (h : Relation.ReflTransGen (fun a b => (a, b) ∈ E) 0 L) :
    Nonempty (TimeMesh E L) := by
  induction h with
  | refl => exact ⟨⟨0, fun _ => 0, rfl, rfl, by omega⟩⟩
  | @tail a b _ hab ih =>
    obtain ⟨M⟩ := ih
    let t := fun k => if k ≤ M.n then M.time k else b
    refine ⟨⟨M.n + 1, t, by simp [t, M.start], by simp [t], ?_⟩⟩
    intro i hi
    by_cases hn : i < M.n
    · simpa only [t, ite_eq_left hn.le, ite_eq_left (Nat.succ_le_of_lt hn)] using M.mem i hn
    · have he : i = M.n := by omega
      subst i
      simpa only [t, ite_eq_left le_rfl, ite_eq_right (Nat.not_succ_le_self _), M.finish] using hab

theorem TimeMesh.time_lt {E : Finset (ℝ × ℝ)} {L : ℝ} (M : TimeMesh E L)
    (hE : ∀ e ∈ E, e.1 < e.2) {i j : ℕ} (hij : i < j) (hj : j ≤ M.n) :
    M.time i < M.time j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have hl := hE _ (M.mem j (by omega))
    rcases (Nat.le_of_lt_succ hij).eq_or_lt with rfl | h
    · exact hl
    · exact (ih h (by omega)).trans hl

theorem TimeMesh.time_le {E : Finset (ℝ × ℝ)} {L : ℝ} (M : TimeMesh E L)
    (hE : ∀ e ∈ E, e.1 < e.2) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ M.n) :
    M.time i ≤ M.time j := by
  rcases hij.eq_or_lt with rfl | h
  · exact le_rfl
  · exact (M.time_lt hE h hj).le

theorem TimeMesh.floor {E : Finset (ℝ × ℝ)} {L : ℝ} (M : TimeMesh E L) {u : ℝ}
    (hu : u ∈ Ico 0 L) :
    ∃ i < M.n, u ∈ Ico (M.time i) (M.time (i + 1)) := by
  classical
  have hn : 0 < M.n := by
    by_contra! h
    have hf := M.finish
    rw [show M.n = 0 by omega, M.start] at hf
    linarith [hu.1, hu.2]
  let F := (range M.n).filter fun i => M.time i ≤ u
  have hF : F.Nonempty := ⟨0, mem_filter.mpr ⟨mem_range.mpr hn, M.start.symm ▸ hu.1⟩⟩
  let i := F.max' hF
  have hi := mem_filter.mp (F.max'_mem hF)
  refine ⟨i, mem_range.mp hi.1, hi.2, ?_⟩
  by_contra! h
  by_cases hn' : i + 1 < M.n
  · have hin : i + 1 ∈ F := mem_filter.mpr ⟨mem_range.mpr hn', h⟩
    have hle := F.le_max' (i + 1) hin
    change i + 1 ≤ i at hle
    omega
  · rw [show i + 1 = M.n by have := mem_range.mp hi.1; omega, M.finish] at h
    exact (not_le_of_gt hu.2) h

theorem TimeMesh.mesh_cost_le {γ : ℝ → α} {E : Finset (ℝ × ℝ)} {L s : ℝ} (M : TimeMesh E L)
    (hE : ∀ e ∈ E, LegalInterval γ s e) :
    ∑ i ∈ range M.n, dist (γ (M.time i)) (γ (M.time (i + 1))) ≤ ∑ e ∈ E, intervalCost γ e := by
  classical
  let f := fun i => (M.time i, M.time (i + 1))
  refine sum_le_sum_of_injOn f ?_ ?_ (fun _ _ => le_rfl) (fun _ _ _ => dist_nonneg)
  · intro i hi j hj h
    have hi' := mem_range.mp hi
    have hj' := mem_range.mp hj
    have he := congrArg Prod.fst h
    rcases lt_trichotomy i j with hij | hij | hij
    · exact (ne_of_lt (M.time_lt (fun e he => (hE e he).1) hij hj'.le) he).elim
    · exact hij
    · exact (ne_of_lt (M.time_lt (fun e he => (hE e he).1) hij hi'.le) he.symm).elim
  · intro e he
    obtain ⟨i, hi, rfl⟩ := mem_image.mp he
    exact M.mem i (mem_range.mp hi)

theorem TimeMesh.subpath_le {γ : ℝ → α} {E : Finset (ℝ × ℝ)} {L : ℝ} (M : TimeMesh E L)
    {i j : ℕ} (hij : i ≤ j) :
    dist (γ (M.time i)) (γ (M.time j)) ≤ ∑ k ∈ Finset.Ico i j,
      dist (γ (M.time k)) (γ (M.time (k + 1))) := by
  induction j with
  | zero =>
    have h : i = 0 := by omega
    simp [h]
  | succ j ih =>
    rcases hij.eq_or_lt with rfl | h
    · simp
    · rw [Finset.sum_Ico_succ_top (Nat.le_of_lt_succ h)]
      exact (dist_triangle _ (γ (M.time j)) _).trans
        (add_le_add (ih (Nat.le_of_lt_succ h)) le_rfl)

theorem TimeMesh.merge_intervals {γ : ℝ → α} {E : Finset (ℝ × ℝ)} {L s b : ℝ}
    (M : TimeMesh E L) (hE : ∀ e ∈ E, LegalInterval γ s e) (hsb : s ≤ b)
    {ι : Type*} (Z : Finset ι) (l r : ι → ℕ)
    (hlr : ∀ z ∈ Z, l z < r z ∧ r z ≤ M.n)
    (hdis : (↑Z : Set ι).PairwiseDisjoint (fun z => Finset.Ico (l z) (r z)))
    (hlegal : ∀ z ∈ Z, LegalInterval γ b (M.time (l z), M.time (r z))) :
    partitionPrice γ L b ≤ (∑ e ∈ E, intervalCost γ e) -
      ∑ z ∈ Z, ((∑ k ∈ Finset.Ico (l z) (r z), dist (γ (M.time k)) (γ (M.time (k + 1)))) -
        dist (γ (M.time (l z))) (γ (M.time (r z)))) := by
  classical
  let U := Z.biUnion (fun z => Finset.Ico (l z) (r z))
  let e := fun i => (M.time i, M.time (i + 1))
  let f := fun z => (M.time (l z), M.time (r z))
  let A := (range M.n \ U).image e
  let B := Z.image f
  let C := A ∪ B
  have hU : U ⊆ range M.n := by
    intro i hi
    obtain ⟨z, hz, hi⟩ := mem_biUnion.mp hi
    exact mem_range.mpr ((mem_Ico.mp hi).2.trans_le (hlr z hz).2)
  have hpath (k : ℕ) (hk : k ≤ M.n) (hout : ∀ z ∈ Z, ¬ (l z < k ∧ k < r z)) :
      Relation.ReflTransGen (fun a b => (a, b) ∈ C) 0 (M.time k) := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      by_cases h0 : k = 0
      · rw [h0, M.start]
      have hk0 : k - 1 + 1 = k := by omega
      by_cases hu : k - 1 ∈ U
      · obtain ⟨z, hz, hzu⟩ := mem_biUnion.mp hu
        have hzu := mem_Ico.mp hzu
        have he : r z = k := by
          have h := hout z hz
          omega
        have hleft : ∀ y ∈ Z, ¬ (l y < l z ∧ l z < r y) := by
          intro y hy hc
          have hne : z ≠ y := by rintro rfl; omega
          exact (disjoint_left.mp (hdis hz hy hne))
            (mem_Ico.mpr ⟨le_rfl, (hlr z hz).1⟩) (mem_Ico.mpr ⟨hc.1.le, hc.2⟩)
        have hreach := ih (l z) (by omega) (by omega) hleft
        rw [← he]
        exact hreach.tail (mem_union.mpr (Or.inr (mem_image.mpr ⟨z, hz, rfl⟩)))
      · have hk' : k - 1 < M.n := by omega
        have hout' : ∀ z ∈ Z, ¬ (l z < k - 1 ∧ k - 1 < r z) := by
          intro z hz h
          exact hu (mem_biUnion.mpr ⟨z, hz, mem_Ico.mpr ⟨h.1.le, h.2⟩⟩)
        have he : e (k - 1) ∈ C := mem_union.mpr
          (Or.inl (mem_image.mpr ⟨_, mem_sdiff.mpr ⟨mem_range.mpr hk', hu⟩, rfl⟩))
        change (M.time (k - 1), M.time (k - 1 + 1)) ∈ C at he
        rw [hk0] at he
        exact (ih _ (by omega) hk'.le hout').tail he
  have hC : PartitionCover γ L b C := by
    refine ⟨?_, ?_⟩
    · intro p hp
      rcases mem_union.mp hp with hp | hp
      · obtain ⟨i, hi, rfl⟩ := mem_image.mp hp
        have h := hE _ (M.mem i (mem_range.mp (mem_sdiff.mp hi).1))
        exact ⟨h.1, fun x hx y hy => (h.2 x hx y hy).trans hsb⟩
      · obtain ⟨z, hz, rfl⟩ := mem_image.mp hp
        exact hlegal z hz
    · rw [← M.finish]
      exact hpath M.n le_rfl fun z hz h => (not_lt_of_ge (hlr z hz).2) h.2
  have hcost : ∑ p ∈ C, intervalCost γ p ≤
      (∑ i ∈ range M.n \ U, intervalCost γ (e i)) + ∑ z ∈ Z, intervalCost γ (f z) := by
    have h₀ := sum_union_inter (s₁ := A) (s₂ := B) (f := intervalCost γ)
    have h₁ := sum_nonneg (s := A ∩ B) (f := intervalCost γ) fun _ _ => dist_nonneg
    have h₂ := sum_image_le_of_nonneg (s := range M.n \ U) (g := e) (f := intervalCost γ)
      (fun _ _ => dist_nonneg)
    have h₃ := sum_image_le_of_nonneg (s := Z) (g := f) (f := intervalCost γ)
      (fun _ _ => dist_nonneg)
    change ∑ p ∈ A ∪ B, intervalCost γ p ≤ _
    change ∑ p ∈ A, intervalCost γ p ≤ _ at h₂
    change ∑ p ∈ B, intervalCost γ p ≤ _ at h₃
    linarith
  have hsplit := sum_sdiff (f := fun i => intervalCost γ (e i)) hU
  rw [sum_biUnion hdis] at hsplit
  have hs₀ := M.mesh_cost_le hE
  have hs₁ := hC.price_le
  have hs₂ :
      ∑ z ∈ Z, ((∑ k ∈ Finset.Ico (l z) (r z), intervalCost γ (e k)) - intervalCost γ (f z)) =
        (∑ z ∈ Z, ∑ k ∈ Finset.Ico (l z) (r z), intervalCost γ (e k)) -
          ∑ z ∈ Z, intervalCost γ (f z) := sum_sub_distrib _ _
  change _ ≤ (∑ p ∈ E, intervalCost γ p) -
    ∑ z ∈ Z, ((∑ k ∈ Finset.Ico (l z) (r z), intervalCost γ (e k)) - intervalCost γ (f z))
  rw [hs₂]
  change ∑ i ∈ range M.n, intervalCost γ (e i) ≤ _ at hs₀
  linarith

end DeterministicInsertion
