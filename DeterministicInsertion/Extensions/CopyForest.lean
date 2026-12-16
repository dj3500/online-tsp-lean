module

public import DeterministicInsertion.Extensions.Routing

/-! The finite copy-count tree obtained from a batch's routing trace. -/

@[expose] public section

open Finset
open scoped BigOperators Classical

namespace DeterministicInsertion.Extension

namespace Routing

variable {V : Type*} [DecidableEq V] (C : Routing V) (l : List (CopyId V))

abbrev Node (V : Type*) := Σ _ : ℕ, V

def active (i : ℕ) : Finset V := ((C.layer 0 i l).map CopyId.node).toFinset

theorem mem_active {l : List (CopyId V)} {i : ℕ} {p : V} :
    p ∈ C.active l i ↔ ∃ x ∈ C.layer 0 i l, x.node = p := by
  simp only [active, List.mem_toFinset, List.mem_map]

def history (v : Node V) : List V :=
  C.childHistory (v.1 - 1) v.2 (C.layer 0 (v.1 - 1) l)

def branch (v : Node V) : Finset (Node V) :=
  ({v.1 - 1} : Finset ℕ).sigma fun _ => (C.history l v).toFinset

theorem mem_branch {l : List (CopyId V)} {v w : Node V} :
    w ∈ C.branch l v ↔ w.1 = v.1 - 1 ∧ w.2 ∈ C.active l (v.1 - 1) ∧ C.parent (v.1 - 1) w.2 = v.2 := by
  rw [branch, mem_sigma, mem_singleton, List.mem_toFinset, history, C.mem_childHistory, C.mem_active]
  constructor
  · rintro ⟨he,x,hx,he',hp⟩
    exact ⟨he,⟨x,hx,he'⟩,he' ▸ hp⟩
  · rintro ⟨he,⟨x,hx,he'⟩,hp⟩
    exact ⟨he,x,hx,he',he'.symm ▸ hp⟩

def copyCount (v : Node V) : ℕ :=
  if v.1 = 0 then (l.map CopyId.node).count v.2
  else localCopies (C.bin (v.1 - 1)) C.overflow (C.history l v)

def excess (v : Node V) : ℕ := overflowUsed (C.bin (v.1 - 1)) (C.history l v)

theorem count_le_copies {h : ℕ} {v : V} (hn : l.Nodup) (hQ : 0 < C.overflow)
    (hU : ∀ i p, C.bin i p < C.preferred) :
    ((C.layer 0 h l).map CopyId.node).count v ≤ C.copyCount l ⟨h,v⟩ := by
  cases h with
  | zero => exact le_rfl
  | succ h =>
    let L := C.layer 0 (h + 1) l
    let I := L.toFinset.filter fun x => x.node = v
    let K := localCopies (C.bin h) C.overflow (C.childHistory h v (C.layer 0 h l))
    have hN : L.Nodup := C.layer_nodup 0 _ hn
    have hc : I.card = (L.map CopyId.node).count v := by
      dsimp only [I]
      rw [hN.card_eq_countP, List.count_eq_countP, List.countP_map]
      congr 1
    have hi : Set.InjOn CopyId.serial (↑I : Set (CopyId V)) := by
      intro x hx y hy he
      have h := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
      cases x; cases y
      congr
    have hm : Set.MapsTo CopyId.serial (↑I : Set (CopyId V)) (↑(range K) : Set ℕ) := by
      intro x hx
      obtain ⟨hx', he⟩ := mem_filter.mp hx
      have h := C.parents_serial_lt (l := C.layer 0 h l) (i := h)
        (show x ∈ C.parents h (C.layer 0 h l) by
          simpa only [L, layer, zero_add] using List.mem_toFinset.mp hx') hQ
        (fun p _ => hU h p.node)
      rw [he] at h
      exact mem_range.mpr h
    have h := card_le_card_of_injOn _ hm hi
    rw [card_range, hc] at h
    exact h

theorem copyCount_pos {i : ℕ} {p : V} (hp : p ∈ C.active l i) :
    0 < C.copyCount l ⟨i,p⟩ := by
  obtain ⟨x,hx,rfl⟩ := C.mem_active.mp hp
  cases i with
  | zero =>
    exact List.count_pos_iff.mpr (List.mem_map_of_mem hx)
  | succ i =>
    obtain ⟨y,hy,he⟩ := C.parents_origin hx
    have hm : y.node ∈ C.history l ⟨i+1,x.node⟩ := by
      apply C.mem_childHistory.mpr
      exact ⟨y,by simpa only [Nat.add_sub_cancel] using hy,rfl,
        by simpa only [Nat.add_sub_cancel,zero_add] using he.symm⟩
    exact localCopies_positive _ _ (fun he => by simp [he] at hm)

theorem count_history {i : ℕ} {p w : V} (hw : C.parent i w = p) :
    (C.childHistory i p (C.layer 0 i l)).count w = ((C.layer 0 i l).map CopyId.node).count w := by
  let r := C.layer 0 i l
  change (C.childHistory i p r).count w = (r.map CopyId.node).count w
  induction r with
  | nil => rfl
  | cons x r ih =>
    unfold childHistory at ih ⊢
    by_cases hp : C.parent i x.node = p
    · simp only [List.filter_cons, hp, decide_true, ite_true, List.map_cons]
      rw [List.count_cons, List.count_cons, ih]
    · have h : x.node ≠ w := fun he => hp (he.symm ▸ hw)
      simp [hp, h, ih]

private theorem sum_counts (r : List V) : ∑ v ∈ r.toFinset, r.count v = r.length :=
  by simp

theorem excess_bound (v : Node V) (ordered : Prop) [Decidable ordered]
    (hinj : ordered → Set.InjOn (C.bin (v.1 - 1)) {x | x ∈ C.history l v})
    (hn : l.Nodup) (hQ : 0 < C.overflow) (hbin : ∀ i p, C.bin i p < C.preferred) :
    (C.excess l v : ℝ) ≤
      (if ordered then 0 else ((C.branch l v).card : ℝ)) +
        ∑ w ∈ C.branch l v, ((C.copyCount l w : ℝ) - 1) := by
  let r := C.history l v
  let i := v.1 - 1
  have hr := overflow_due_to_copies (C.bin i) r ordered hinj
  have hr' : (C.excess l v : ℝ) ≤ (if ordered then 0 else (r.toFinset.card : ℝ)) +
      (r.length - (r.toFinset.card : ℝ)) := by
    have hc := List.toFinset_card_le r
    by_cases h : ordered <;> simp only [h, ite_true, ite_false] at hr ⊢
    · exact_mod_cast hr
    · exact_mod_cast hr
  rw [← sum_counts r] at hr'
  dsimp only [branch]
  rw [card_sigma, sum_sigma, sum_singleton, sum_singleton]
  change _ ≤ (if ordered then 0 else (r.toFinset.card : ℝ)) +
    ∑ w ∈ r.toFinset, ((C.copyCount l ⟨i,w⟩ : ℝ) - 1)
  push_cast at hr'
  have hcard : (r.toFinset.card : ℝ) = ∑ _ ∈ r.toFinset, (1 : ℝ) := by simp
  conv at hr' => rhs; rhs; rhs; rw [hcard]
  rw [← sum_sub_distrib] at hr'
  refine hr'.trans (add_le_add (le_refl _) (sum_le_sum fun w hw => ?_))
  have hp := (C.mem_childHistory.mp (List.mem_toFinset.mp hw))
  have h : C.parent i w = v.2 := by obtain ⟨x, _, rfl, he⟩ := hp; exact he
  refine sub_le_sub_right ?_ _
  exact_mod_cast ((C.count_history l h).trans_le (C.count_le_copies l hn hQ hbin))

def internal (h : ℕ) : Finset (Node V) := (Icc 1 h).sigma (C.active l)
def leaves : Finset (Node V) := ({0} : Finset ℕ).sigma (C.active l)

theorem mem_internal {l : List (CopyId V)} {h : ℕ} {v : Node V} :
    v ∈ C.internal l h ↔ 0 < v.1 ∧ v.1 ≤ h ∧ v.2 ∈ C.active l v.1 := by
  simp only [internal, mem_sigma, mem_Icc, Nat.one_le_iff_ne_zero, Nat.pos_iff_ne_zero, and_assoc]

theorem mem_leaves {l : List (CopyId V)} {v : Node V} :
    v ∈ C.leaves l ↔ v.1 = 0 ∧ v.2 ∈ C.active l 0 := by
  rw [leaves, mem_sigma, mem_singleton]
  constructor
  · rintro ⟨he,h⟩; exact ⟨he,he ▸ h⟩
  · rintro ⟨he,h⟩; exact ⟨he,he.symm ▸ h⟩

theorem mem_active_nodes {l : List (CopyId V)} {h : ℕ} {v : Node V} :
    v ∈ C.internal l h ∪ C.leaves l ↔ v.1 ≤ h ∧ v.2 ∈ C.active l v.1 := by
  rw [mem_union, C.mem_internal, C.mem_leaves]
  constructor
  · rintro (⟨_,h₀,h₁⟩ | ⟨h₀,h₁⟩)
    · exact ⟨h₀,h₁⟩
    · exact ⟨by omega,h₀.symm ▸ h₁⟩
  · rintro ⟨h₀,h₁⟩
    by_cases he : v.1 = 0
    · exact Or.inr ⟨he,he ▸ h₁⟩
    · exact Or.inl ⟨by omega,h₀,h₁⟩

theorem branches_disjoint (h : ℕ) : (↑(C.internal l h) : Set (Node V)).PairwiseDisjoint (C.branch l) := by
  intro v hv w hw hne
  refine Finset.disjoint_left.mpr fun x hx hy => hne ?_
  obtain ⟨h₀,_,h₁⟩ := C.mem_branch.mp hx
  obtain ⟨h₂,_,h₃⟩ := C.mem_branch.mp hy
  have he : v.1 = w.1 := by
    have hv := (C.mem_internal.mp hv).1
    have hw := (C.mem_internal.mp hw).1
    omega
  have he' : v.2 = w.2 := h₁.symm.trans (by rwa [← he] at h₃)
  cases v; cases w
  cases he
  congr

theorem branches_cover {h : ℕ} {root : V} (hroot : C.active l h = {root}) :
    (C.internal l h).biUnion (C.branch l) = (C.internal l h ∪ C.leaves l).erase ⟨h,root⟩ := by
  ext x
  rw [mem_biUnion, mem_erase, C.mem_active_nodes]
  constructor
  · rintro ⟨v,hv,hx⟩
    obtain ⟨hv₀,hvh,hvp⟩ := C.mem_internal.mp hv
    obtain ⟨he,hx,ht⟩ := C.mem_branch.mp hx
    exact ⟨fun h => by have hx' : x.1 = _ := congrArg Sigma.fst h
                       change x.1 = _ at hx'
                       simp only at hx'
                       omega, by omega, he.symm ▸ hx⟩
  · rintro ⟨hn,hh,hmem⟩
    have hlt : x.1 < h := by
      by_contra! hge
      have he : x.1 = h := by omega
      have hp := hmem
      rw [he,hroot,mem_singleton] at hp
      apply hn
      obtain ⟨i,v⟩ := x
      cases he
      cases hp
      rfl
    let v : Node V := ⟨x.1 + 1, C.parent x.1 x.2⟩
    have hprev : v.1 - 1 = x.1 := Nat.add_sub_cancel _ _
    have hx : ∃ a ∈ C.layer 0 x.1 l, a.node = x.2 := C.mem_active.mp hmem
    obtain ⟨a,ha,ha'⟩ := hx
    have hp : v.2 ∈ C.active l v.1 := by
      obtain ⟨b,hb,hb'⟩ := C.parent_exists ha
      refine C.mem_active.mpr ⟨b, ?_, ?_⟩
      · simpa only [v, layer, zero_add] using hb
      · rw [hb', ha']
    exact ⟨v, C.mem_internal.mpr ⟨by dsimp [v]; omega, by dsimp [v]; omega, hp⟩,
      C.mem_branch.mpr ⟨hprev.symm, by rwa [hprev], by rw [hprev]⟩⟩

noncomputable def copyBudget (h g : ℕ) (base : ℤ) (hh : 0 < h) (root : V)
    (hroot : C.active l h = {root}) (ordered : Node V → Prop) : CopyBudget (Node V) where
  root := ⟨h,root⟩
  internal := C.internal l h
  leaves := C.leaves l
  children := C.branch l
  root_mem := C.mem_internal.mpr ⟨hh,le_rfl,by rw [hroot]; exact mem_singleton_self _⟩
  leaves_disjoint := disjoint_left.mpr fun v hv hw => by
    have h₀ := (C.mem_internal.mp hv).1
    have h₁ := (C.mem_leaves.mp hw).1
    omega
  children_disjoint := C.branches_disjoint l h
  children_union := C.branches_cover l hroot
  radius := fun v => scale (base + (g : ℤ) * v.1)
  positive := fun _ => scale_pos _
  copies := C.copyCount l
  overflow := C.excess l
  disorder := fun v => if ordered v then 0 else (C.branch l v).card
  active := fun v hv => C.copyCount_pos l (C.mem_active_nodes.mp hv).2

theorem forest_overflow {h g N : ℕ} {base : ℤ} (hh : 0 < h) (hn : l.Nodup) (root : V)
    (hroot : C.active l h = {root}) (ordered : Node V → Prop)
    (hQ : C.overflow = overflowCount g)
    (hbin : ∀ i x, C.bin i x < C.preferred)
    (hord : ∀ v ∈ C.internal l h, ordered v → Set.InjOn (C.bin (v.1 - 1)) {x | x ∈ C.history l v})
    (hN : l.length ≤ N)
    {L : ℝ} (hband₀ : scale (base + (g : ℤ) * h) ≤ L)
    (hband₁ : L < (3 / 2) * scale (base + (g : ℤ) * h))
    (hbottom : N * scale base ≤ scale (base + (g : ℤ) * h))
    (hD : (C.copyBudget l h g base hh root hroot ordered).disorderWeight ≤ disorderConstant g * L) :
    (C.copyBudget l h g base hh root hroot ordered).overflowWeight ≤ overflowConstant g * L ∧
      C.copyCount l ⟨h,root⟩ ≤ rootCopyBound g := by
  let B := C.copyBudget l h g base hh root hroot ordered
  have hq₀ : 0 < C.overflow := by
    have h := Nat.le_ceil (2 * scale (g : ℤ))
    have h' : (0 : ℝ) < overflowCount g := by
      change _ < (⌈2 * scale (g : ℤ)⌉₊ : ℝ)
      linarith [scale_pos (g : ℤ)]
    rw [hQ]
    exact_mod_cast h'
  change B.overflowWeight ≤ overflowConstant g * L ∧ B.copies B.root ≤ rootCopyBound g
  have hR : B.radius B.root = scale (base + (g : ℤ) * h) := rfl
  apply B.overflow_bound g N (r := scale base) (hR ▸ hband₀) (hR ▸ hband₁) ?_ ?_ (scale_pos base).le
    (hR ▸ hbottom) ?_ hD ?_ ?_
  · intro v hv w hw
    obtain ⟨he,_,_⟩ := C.mem_branch.mp hw
    have hv' := (C.mem_internal.mp hv).1
    change scale (base + (g : ℤ) * v.1) = scale g * scale (base + (g : ℤ) * w.1)
    rw [← scale_add, he]
    congr 1
    have h₀ : (↑(v.1 - 1) : ℤ) = ↑v.1 - 1 := by omega
    rw [h₀]
    ring
  · intro w hw
    change scale (base + (g : ℤ) * w.1) = _
    simp only [(C.mem_leaves.mp hw).1, Nat.cast_zero, mul_zero, add_zero]
  · change ∑ w ∈ C.leaves l, C.copyCount l w ≤ _
    rw [leaves, sum_sigma, sum_singleton]
    have hs := sum_counts (l.map CopyId.node)
    rw [List.length_map] at hs
    exact hs.trans_le hN
  · intro v hv
    have hv' := (C.mem_internal.mp hv).1
    have h := extra_copies_le_overflow (C.bin (v.1 - 1)) C.overflow (C.history l v)
    have hv₀ : 0 < C.copyCount l v := C.copyCount_pos l (C.mem_internal.mp hv).2.2
    change (overflowCount g : ℝ) * ((C.copyCount l v : ℝ) - 1) ≤ C.excess l v
    have h' : C.overflow * (C.copyCount l v - 1) ≤ C.excess l v := by
      simpa only [copyCount, excess, ite_eq_right (by omega : v.1 ≠ 0)] using h
    have hx : ((C.copyCount l v - 1 : ℕ) : ℝ) = (C.copyCount l v : ℝ) - 1 := by
      rw [Nat.cast_sub hv₀, Nat.cast_one]
    have h'' : (C.overflow : ℝ) * ((C.copyCount l v - 1 : ℕ) : ℝ) ≤ C.excess l v := by
      exact_mod_cast h'
    rwa [hQ, hx] at h''
  · intro v hv
    have h := C.excess_bound l v (ordered v) (hord v hv) hn hq₀ hbin
    by_cases he : ordered v <;> simpa only [B, copyBudget, he, ite_true, ite_false, Nat.cast_zero] using h

end Routing

end DeterministicInsertion.Extension
