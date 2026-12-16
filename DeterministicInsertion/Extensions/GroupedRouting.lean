module

public import DeterministicInsertion.Extensions.CopyForest
public import DeterministicInsertion.Extensions.Epochs

/-! Applying the copy allocator to the grouped guide, with its one-batch space bound. -/

@[expose] public section

open Finset
open scoped BigOperators Classical

namespace DeterministicInsertion.Extension

def bandLevel (base : ℤ) (g i : ℕ) : ℤ := base + (g : ℤ) * i

theorem bandLevel_sub (base : ℤ) (g : ℕ) {i : ℕ} (hi : 0 < i) :
    bandLevel base g i - g = bandLevel base g (i - 1) := by
  have he : (↑(i - 1) : ℤ) = ↑i - 1 := by omega
  rw [bandLevel, bandLevel, he]
  ring

theorem bandLevel_injective (base : ℤ) {g : ℕ} (hg : 0 < g) :
    Function.Injective (bandLevel base g) := by
  intro i j he
  have hg' : 0 < (g : ℤ) := by exact_mod_cast hg
  have h : (g : ℤ) * (i : ℤ) = (g : ℤ) * j := add_left_cancel he
  exact_mod_cast mul_left_cancel₀ hg'.ne' h

variable {V Y : Type*} [PseudoMetricSpace Y]

noncomputable def groupedRouting (T : LevelTree V Y) (base : ℤ) (g : ℕ) : Routing V where
  preferred := preferredCount g
  overflow := overflowCount g
  parent i := T.ancestor (bandLevel base g i) (bandLevel base g (i + 1))
  bin i u :=
    let j := bandLevel base g (i + 1)
    let p := T.ancestor (bandLevel base g i) j u
    min (preferredCount g - 1) (preferredSlot T g j p u)

variable (T : LevelTree V Y) (base : ℤ) (g : ℕ)

theorem preferredCount_positive : 0 < preferredCount g := by
  have h := Nat.le_ceil ((12 : ℝ) * scale g)
  have hp := scale_pos (g : ℤ)
  have he : 0 < (preferredCount g : ℝ) := by
    change 0 < (⌈12 * scale (g : ℤ)⌉₊ : ℝ)
    linarith
  exact_mod_cast he

theorem grouped_bin_bound (i : ℕ) (u : V) :
    (groupedRouting T base g).bin i u < (groupedRouting T base g).preferred := by
  change min (preferredCount g - 1) _ < preferredCount g
  exact (min_le_left _ _).trans_lt (by have := preferredCount_positive g; omega)

theorem grouped_bin {i : ℕ} {u : V} (hu : T.At (bandLevel base g i) u) :
    (groupedRouting T base g).bin i u = preferredSlot T g (bandLevel base g (i + 1))
      ((groupedRouting T base g).parent i u) u := by
  let j := bandLevel base g (i + 1)
  have he : j - g = bandLevel base g i := by
    rw [bandLevel_sub base g (by omega : 0 < i + 1), Nat.add_sub_cancel]
  have hB : InBlock T ((groupedRouting T base g).parent i u) j (j - g) u := by
    rw [he]; exact ⟨hu,rfl⟩
  change min (preferredCount g - 1) (preferredSlot T g j ((groupedRouting T base g).parent i u) u) = _
  exact min_eq_right (by have := preferredSlot_lt T hB; omega)

theorem grouped_active {l : List (CopyId V)} (hbottom : ∀ a ∈ l, T.At base a.node) (i : ℕ) :
    ∀ x ∈ (groupedRouting T base g).active l i, T.At (bandLevel base g i) x := by
  let C := groupedRouting T base g
  induction i with
  | zero =>
    intro x hx
    obtain ⟨a,ha,rfl⟩ := C.mem_active.mp hx
    simpa [bandLevel] using hbottom a ha
  | succ i ih =>
    intro x hx
    obtain ⟨a,ha,rfl⟩ := C.mem_active.mp hx
    obtain ⟨b,hb,he⟩ := C.parents_origin ha
    have h := ih b.node (C.mem_active.mpr ⟨b,hb,rfl⟩)
    have hlo : bandLevel base g i ≤ bandLevel base g (i + 1) := by
      unfold bandLevel
      rw [Nat.cast_succ, mul_add, mul_one]
      linarith [Nat.cast_nonneg (α := ℤ) g]
    rw [he]
    simpa only [zero_add, C, groupedRouting] using T.ancestor_at hlo h

theorem grouped_top {h : ℕ} {l : List (CopyId V)} (hl : l ≠ [])
    (hbottom : ∀ a ∈ l, T.At base a.node)
    (htop : ∀ p, T.At (bandLevel base g h) p → p = T.root) :
    (groupedRouting T base g).active l h = {T.root} := by
  let C := groupedRouting T base g
  have hR : C.active l h ⊆ {T.root} := fun p hp =>
    mem_singleton.mpr (htop p (grouped_active T base g hbottom h p hp))
  obtain ⟨a, ha⟩ : ∃ a ∈ l, True := by
    cases l with
    | nil => exact (hl rfl).elim
    | cons a r => exact ⟨a, List.mem_cons_self, trivial⟩
  obtain ⟨b,hb,_⟩ := C.layer_climb_occurs 0 h l ha.1
  have hb' : b.node ∈ C.active l h := C.mem_active.mpr ⟨b,hb,rfl⟩
  exact Subset.antisymm hR (fun p hp => by
    have h := hR hb'
    rw [mem_singleton.mp hp, ← mem_singleton.mp h]
    exact hb')

variable [Fintype V]

theorem grouped_disorder_budget
    (F : TourFrame Y) (l : List (CopyId V)) (h : ℕ) (hh : 0 < h) (hg : 0 < g)
    (hbottom : ∀ a ∈ l, T.At base a.node)
    (hroot : (groupedRouting T base g).active l h = {T.root})
    (hsite : ∀ p, T.point p ∈ F.sites)
    (htop : ∀ p, p ≠ T.root → T.birth p ≤ bandLevel base g h)
    (hsc : ∀ j ∈ Finset.Icc base (bandLevel base g h), scale j ≤ F.length)
    (Z : ℤ → Finset Y)
    (hnet : ∀ j ∈ Finset.Icc base (bandLevel base g h), ∀ z ∈ F.sites, ¬ F.Regular z j →
      ∃ a ∈ Z j, dist a z ≤ 4096 * scale j)
    (hZ : ∑ j ∈ Finset.Icc base (bandLevel base g h), scale j * (Z j).card ≤ exceptionalConstant * F.length) :
    ((groupedRouting T base g).copyBudget l h g base hh T.root hroot
      (fun p => BlockOrdered T g (bandLevel base g p.1) p.2)).disorderWeight ≤ disorderConstant g * F.length := by
  let C := groupedRouting T base g
  let J := (Finset.Icc 1 h).image (bandLevel base g)
  have hm (i : ℕ) (hi : i ∈ Finset.Icc 1 h) :
      base ≤ bandLevel base g i - g ∧ bandLevel base g i ≤ bandLevel base g h := by
    obtain ⟨hi₀,hih⟩ := Finset.mem_Icc.mp hi
    rw [bandLevel_sub base g hi₀]
    unfold bandLevel
    have h := mul_le_mul_of_nonneg_left (show (i : ℤ) ≤ h by exact_mod_cast hih) (Int.natCast_nonneg g)
    exact ⟨le_add_of_nonneg_right (by positivity), add_le_add (le_refl _) h⟩
  have hJi : ∀ j ∈ J, base ≤ j - (g : ℤ) ∧ j ≤ bandLevel base g h := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
    exact hm i hi
  have hJdis : (↑J : Set ℤ).PairwiseDisjoint (fun j => Finset.Ioc (j - (g : ℤ)) j) := by
    intro j hj k hk hne
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hk
    refine Finset.disjoint_left.mpr fun x hx hy => ?_
    have hxi := Finset.mem_Ioc.mp hx
    have hxv := Finset.mem_Ioc.mp hy
    have hin : i ≠ v := fun h => hne (congrArg (bandLevel base g) h)
    have hg' : 0 ≤ (g : ℤ) := Int.natCast_nonneg _
    have hm : Monotone (bandLevel base g) := by
      intro i v h
      have h' : (i : ℤ) ≤ v := by exact_mod_cast h
      exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left h' hg')
    rcases hin.lt_or_gt with h | h
    · rw [bandLevel_sub _ _ (Finset.mem_Icc.mp hv).1] at hxv
      exact (not_lt_of_ge (hxi.2.trans (hm (by omega : i ≤ v - 1)))) hxv.1
    · rw [bandLevel_sub _ _ (Finset.mem_Icc.mp hi).1] at hxi
      exact (not_lt_of_ge (hxv.2.trans (hm (by omega : v ≤ i - 1)))) hxi.1
  have hd := disordered_weight F T g hg base (bandLevel base g h) J hJi hJdis hsite htop hsc Z hnet hZ
  rw [Finset.sum_image (bandLevel_injective base hg).injOn] at hd
  refine le_trans ?_ hd
  unfold Routing.copyBudget CopyBudget.disorderWeight Routing.internal
  simp only [Finset.sum_sigma]
  refine Finset.sum_le_sum fun i hi => ?_
  let j := bandLevel base g i
  have hi₀ := (Finset.mem_Icc.mp hi).1
  have hs : j - g = bandLevel base g (i - 1) := bandLevel_sub base g hi₀
  let Q := (C.active l i).filter (fun v => ¬ BlockOrdered T g j v)
  let S := fun v : V => (C.history l ⟨i,v⟩).toFinset
  have hsD (v : V) (hv : v ∈ Q) {x : V} (hx : x ∈ S v) : x ∈ disorderedChildren T g j := by
    obtain ⟨a,ha,rfl,hp⟩ := C.mem_childHistory.mp (List.mem_toFinset.mp hx)
    have hat := grouped_active T base g hbottom (i - 1) a.node (C.mem_active.mpr ⟨a,ha,rfl⟩)
    have he : (i - 1) + 1 = i := Nat.sub_add_cancel hi₀
    have he' : T.ancestor (j - g) j a.node = v := by
      rw [hs]
      change T.ancestor (bandLevel base g (i - 1)) (bandLevel base g ((i - 1) + 1)) a.node = v at hp
      rwa [he] at hp
    refine mem_disorderedChildren.mpr ⟨by rwa [hs], ?_⟩
    rw [he']
    exact (mem_filter.mp hv).2
  have hsdis : (↑Q : Set V).PairwiseDisjoint S := by
    intro u hu v hv hne
    refine Finset.disjoint_left.mpr fun x hx hy => ?_
    obtain ⟨a, _, he, hp⟩ := C.mem_childHistory.mp (List.mem_toFinset.mp hx)
    obtain ⟨b, _, he', hp'⟩ := C.mem_childHistory.mp (List.mem_toFinset.mp hy)
    exact hne (hp.symm.trans ((congrArg (C.parent (i - 1)) (he.trans he'.symm)).trans hp'))
  have hc : ∑ p ∈ Q, (S p).card ≤ (disorderedChildren T g j).card := by
    rw [← Finset.card_biUnion hsdis]
    exact Finset.card_le_card fun x hx => by obtain ⟨v,hv,hx⟩ := Finset.mem_biUnion.mp hx; exact hsD v hv hx
  change (∑ p ∈ C.active l i, scale j * ((if BlockOrdered T g j p then 0 else
    (C.branch l ⟨i,p⟩).card : ℕ) : ℝ)) ≤ _
  push_cast
  have hcard (p : V) : (C.branch l ⟨i,p⟩).card = (S p).card := by
    unfold Routing.branch S
    rw [Finset.card_sigma, Finset.sum_singleton]
  have he (p : V) : scale j * (if BlockOrdered T g j p then 0 else ((C.branch l ⟨i,p⟩).card : ℝ)) =
      if ¬ BlockOrdered T g j p then scale j * ((S p).card : ℝ) else 0 := by
    rw [hcard]
    by_cases h : BlockOrdered T g j p <;> simp [h]
  simp_rw [he, ← Finset.sum_filter]
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hc) (scale_pos j).le

theorem grouped_batch_cells (F : TourFrame Y) (l : List (CopyId V)) (h N : ℕ) (hh : 0 < h) (hg : 0 < g)
    (hn : l.Nodup) (hle : l.length ≤ N)
    (hbottom : ∀ a ∈ l, T.At base a.node)
    (hTop : ∀ p, T.At (bandLevel base g h) p → p = T.root)
    (hsite : ∀ p, T.point p ∈ F.sites)
    (htop : ∀ p, p ≠ T.root → T.birth p ≤ bandLevel base g h)
    (hsc : ∀ j ∈ Finset.Icc base (bandLevel base g h), scale j ≤ F.length)
    (hband₀ : scale (bandLevel base g h) ≤ F.length)
    (hband₁ : F.length < (3 / 2) * scale (bandLevel base g h))
    (hfloor : N * scale base ≤ scale (bandLevel base g h))
    (Z : ℤ → Finset Y)
    (hnet : ∀ j ∈ Finset.Icc base (bandLevel base g h), ∀ z ∈ F.sites, ¬ F.Regular z j →
      ∃ a ∈ Z j, dist a z ≤ 4096 * scale j)
    (hZ : ∑ j ∈ Finset.Icc base (bandLevel base g h), scale j * (Z j).card ≤ exceptionalConstant * F.length)
    {x : CopyId V} {n : ℕ} (hx : (x, some n) ∈ (groupedRouting T base g).cells 0 h l) :
    n < rootCopyBound g * branchCount g ^ h := by
  let C := groupedRouting T base g
  have hl : l ≠ [] := by
    intro he
    have h := List.mem_map_of_mem (f := Prod.fst) hx
    rw [C.cells_keys,he] at h
    exact List.not_mem_nil h
  have hroot := grouped_top T base g hl hbottom hTop
  let ordered := fun v : Routing.Node V => BlockOrdered T g (bandLevel base g v.1) v.2
  have hord (v : Routing.Node V) (hv : v ∈ C.internal l h) (ho : ordered v) :
      Set.InjOn (C.bin (v.1 - 1)) {x | x ∈ C.history l v} := by
    intro a ha b hb he
    let i := v.1 - 1
    have hv₀ := (C.mem_internal.mp hv).1
    have hv' : (i + 1) = v.1 := Nat.sub_add_cancel hv₀
    have hg' : bandLevel base g v.1 - g = bandLevel base g i :=
      bandLevel_sub base g hv₀
    have hc (x : V) (hx : x ∈ C.history l v) : C.parent i x = v.2 ∧ T.At (bandLevel base g i) x := by
      obtain ⟨a,ha,rfl,hr⟩ := C.mem_childHistory.mp hx
      exact ⟨hr, grouped_active T base g hbottom i a.node (C.mem_active.mpr ⟨a,ha,rfl⟩)⟩
    obtain ⟨hap, hAt⟩ := hc a ha
    obtain ⟨hbp, hBt⟩ := hc b hb
    have haB : InBlock T v.2 (bandLevel base g v.1) (bandLevel base g v.1 - g) a := by
      rw [hg']
      exact ⟨hAt, by simpa only [C, groupedRouting, hv'] using hap⟩
    have hbB : InBlock T v.2 (bandLevel base g v.1) (bandLevel base g v.1 - g) b := by
      rw [hg']
      exact ⟨hBt, by simpa only [C, groupedRouting, hv'] using hbp⟩
    have hu := grouped_bin T base g hAt
    have hw := grouped_bin T base g hBt
    rw [hap, hv'] at hu
    rw [hbp, hv'] at hw
    rw [hu, hw] at he
    rcases lt_trichotomy (T.key a) (T.key b) with h | h | h
    · exact (ne_of_lt (ho _ _ haB hbB h) he).elim
    · exact T.key_inj h
    · exact (ne_of_lt (ho _ _ hbB haB h) he.symm).elim
  have hD := grouped_disorder_budget T base g F l h hh hg hbottom hroot hsite htop hsc Z hnet hZ
  obtain ⟨_,hr⟩ := C.forest_overflow l hh hn T.root hroot ordered rfl (grouped_bin_bound T base g)
    hord hle hband₀ hband₁ hfloor hD
  have hQ : 0 < C.overflow := by
    have he := Nat.le_ceil ((2 : ℝ) * scale g)
    have hp : (0 : ℝ) < overflowCount g := by
      change 0 < (⌈(2 : ℝ) * scale g⌉₊ : ℝ)
      linarith [scale_pos (g : ℤ)]
    exact_mod_cast hp
  refine C.cells_fit 0 h (rootCopyBound g) l hQ (grouped_bin_bound T base g) ?_ hx
  intro a ha
  obtain ⟨i, rfl⟩ : ∃ i, h = i + 1 := ⟨h - 1, (Nat.sub_add_cancel hh).symm⟩
  have hm : a.node ∈ C.active l (i+1) := C.mem_active.mpr ⟨a,ha,rfl⟩
  rw [hroot, Finset.mem_singleton] at hm
  have h := C.parents_serial_lt (l := C.layer 0 i l) (i := i)
    (by simpa only [Routing.layer, zero_add] using ha) hQ (fun x _ => grouped_bin_bound T base g i x.node)
  change a.serial < localCopies (C.bin i) C.overflow (C.childHistory i a.node (C.layer 0 i l)) at h
  rw [hm] at h
  exact h.trans_le (by simpa [Routing.copyCount, Routing.history] using hr)

end DeterministicInsertion.Extension
