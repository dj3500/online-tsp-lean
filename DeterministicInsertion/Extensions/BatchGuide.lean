module

public import DeterministicInsertion.Extensions.BatchComparison

/-! The representative guide is a stuttering subsequence of the original guide. -/

@[expose] public section

open Finset
open scoped Classical

namespace DeterministicInsertion.Extension

private theorem count_expand {V : Type*} [DecidableEq V] (a : V) (xs l : List V) :
    (expand xs l).count a = xs.count a * l.count a := by
  induction l with
  | nil => simp [expand]
  | cons x l ih =>
    rw [expand_cons, List.count_append, ih]
    by_cases h : x = a
    · subst x
      simp [Nat.mul_add, Nat.add_comm]
    · simp [List.count_replicate,h]

private theorem ordered_repeat_subtour {V K Y : Type*} [DecidableEq V] [LinearOrder K] [MetricSpace Y]
    (key : V → K) (hkey : Function.Injective key) (point : V → Y) (hp : Function.Injective point)
    {l w : List V} (hw : w.Nodup) (hl : ∀ a ∈ l, a ∈ w)
    (ho : w.Pairwise fun a b => key a ≤ key b) (ho' : l.Pairwise fun a b => key a ≤ key b) :
    linearLength (l.map point) ≤ listCycleLength (w.map point) := by
  let w' := w.filter (fun a => a ∈ l)
  have hw' : w'.Sublist w := List.filter_sublist
  have hn := hw'.nodup hw
  have hmem {a : V} : a ∈ w' ↔ a ∈ l := by
    simp only [w', List.mem_filter, decide_eq_true_eq]
    exact ⟨And.right, fun h => ⟨hl a h,h⟩⟩
  have hP : (expand l w').Perm l := by
    refine List.perm_iff_count.mpr fun a => ?_
    rw [count_expand, hn.count]
    by_cases h : a ∈ l
    · simp [hmem,h]
    · rw [List.count_eq_zero.mpr h, zero_mul]
  have hso : (expand l w').Pairwise fun a b => key a ≤ key b := by
    unfold expand
    refine List.pairwise_flatMap.mpr ⟨?_, ?_⟩
    · intro a ha
      refine List.pairwise_replicate.mpr (Or.inr (le_refl _))
    · refine (List.Pairwise.sublist hw' ho).imp fun hab x hx y hy => ?_
      rwa [(List.eq_of_mem_replicate hx), (List.eq_of_mem_replicate hy)]
  have he := List.Perm.eq_of_pairwise (le := fun a b => key a ≤ key b)
    (fun _ _ _ _ a b => hkey (le_antisymm a b)) hso ho' hP
  let _ : MetricSpace V := MetricSpace.induced point hp inferInstance
  have him (x y : V) : dist (point x) (point y) = dist x y := rfl
  refine (linearLength_le_cycle _).trans ?_
  rw [listCycleLength_map_isometricOn point l (fun x _ y _ => him x y),
    listCycleLength_map_isometricOn point w (fun x _ y _ => him x y), ← he,
    listCycleLength_expand l w' (fun a ha => hmem.mp ha)]
  exact listCycleLength_sublist hw'

namespace Routing

variable {V Y K : Type*} [DecidableEq V] [LinearOrder K] (C : Routing V) (l : List (CopyId V))

theorem guideRead_map (f : V → Y) (key : V → K) (i : ℕ) (u : V) :
    (C.guideRead l f key i u).word = (C.guideRead l id key i u).word.map f := by
  induction i generalizing u with
  | zero =>
    simp only [guideRead,nodeRead,copyRead]
    cases he : C.copiesAt l 0 u with
    | nil => rfl
    | cons a r =>
      simp [Piece.joinOr, Piece.join, Piece.word, List.map_flatMap, List.flatMap_map]
  | succ i ih =>
    simp only [guideRead]
    cases he : C.orderedChildren l key ⟨i+1,u⟩ with
    | nil => rfl
    | cons a r =>
      simp only [List.map_cons, Piece.joinOr, Piece.word_join, List.flatMap_cons, List.map_append,
        List.flatMap_map, List.map_flatMap, ih]

theorem guideRead_origin (key : V → K) (i : ℕ) {u x : V}
    (hu : u ∈ C.active l i) (hx : x ∈ (C.guideRead l id key i u).word) :
    ∃ a ∈ l, a.node = x ∧ C.climb 0 i a.node = u := by
  induction i generalizing u x with
  | zero =>
    simp only [guideRead, nodeRead] at hx
    have hne : C.copiesAt l 0 u ≠ [] := by
      obtain ⟨a,ha,he⟩ := C.mem_active.mp hu
      exact fun he' => List.not_mem_nil (he' ▸ C.mem_copiesAt.mpr ⟨ha,he⟩)
    rw [Piece.word_joinOr (fun he => hne (List.map_eq_nil_iff.mp he))] at hx
    obtain ⟨p,hp,hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hp
    have he := List.mem_singleton.mp hx
    exact ⟨a,(C.mem_copiesAt.mp ha).1,he.symm,(C.mem_copiesAt.mp ha).2⟩
  | succ i ih =>
    rw [guideRead, Piece.word_joinOr (fun he =>
      C.children_nonempty l hu key (List.map_eq_nil_iff.mp he))] at hx
    obtain ⟨p,hp,hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hp
    obtain ⟨a,ha,he,hcl⟩ := ih (C.child_present l hv) hx
    obtain ⟨b, hb, h₀, h₁⟩ := C.mem_childHistory.mp (C.mem_orderedChildren.mp hv)
    refine ⟨a,ha,he,?_⟩
    rw [climb_succ_last,zero_add,hcl]
    simpa only [Nat.add_sub_cancel,h₀] using h₁

end Routing

variable {V Y : Type*} [MetricSpace Y]

theorem grouped_climb (T : LevelTree V Y) (base : ℤ) (g i : ℕ) (v : V) :
    (groupedRouting T base g).climb 0 i v = T.ancestor base (bandLevel base g i) v := by
  let C := groupedRouting T base g
  induction i with
  | zero =>
    simp only [Routing.climb,bandLevel,Nat.cast_zero,mul_zero,add_zero,LevelTree.ancestor,sub_self,Int.toNat_zero,LevelTree.climb]
  | succ i ih =>
    rw [Routing.climb_succ_last,zero_add,ih]
    let j := bandLevel base g i
    have h : base ≤ j := le_add_of_nonneg_right (by positivity)
    have hj : bandLevel base g (i+1) = j + (g : ℤ) := by dsimp [j,bandLevel]; ring
    have he : T.ancestor j (j + g) = T.climb j g := by
      ext x
      unfold LevelTree.ancestor
      congr 1
      omega
    change T.ancestor j (bandLevel base g (i+1)) (T.ancestor base j v) = _
    rw [hj, he, T.ancestor_climb h]

theorem grouped_guide_order (T : LevelTree V Y) (base : ℤ) (g : ℕ)
    (l : List (CopyId V)) (hbottom : ∀ x ∈ l, T.At base x.node) (i : ℕ) {u : V}
    (hu : u ∈ (groupedRouting T base g).active l i) :
    ((groupedRouting T base g).guideRead l id T.key i u).word.Pairwise (fun a b => T.key a ≤ T.key b) := by
  let C := groupedRouting T base g
  induction i generalizing u with
  | zero =>
    refine List.pairwise_iff_getElem.mpr ?_
    intro a b ha hb _
    obtain ⟨x,hx,hx₀,hx₁⟩ := C.guideRead_origin l T.key 0 hu (List.getElem_mem ha)
    obtain ⟨y,hy,hy₀,hy₁⟩ := C.guideRead_origin l T.key 0 hu (List.getElem_mem hb)
    change x.node = u at hx₁
    change y.node = u at hy₁
    rw [← hx₀, ← hy₀, hx₁, hy₁]
  | succ i ih =>
    rw [Routing.guideRead, Routing.Piece.word_joinOr (fun he =>
      C.children_nonempty l hu T.key (List.map_eq_nil_iff.mp he)), List.flatMap_map]
    apply List.pairwise_flatMap.mpr
    refine ⟨fun x hx => ih (C.child_present l hx), ?_⟩
    refine (C.children_pairwise l T.key T.key_inj ⟨i+1,u⟩).imp_of_mem ?_
    intro v w hv hw h x hx y hy
    have hv' := C.child_present l hv
    have hw' := C.child_present l hw
    obtain ⟨a,ha,rfl,ha'⟩ := C.guideRead_origin l T.key i hv' hx
    obtain ⟨b,hb,rfl,hb'⟩ := C.guideRead_origin l T.key i hw' hy
    rw [grouped_climb] at ha' hb'
    by_contra! h
    have hh := T.ancestor_mono (j := bandLevel base g i) (hbottom b hb) (hbottom a ha) h.le
    rw [ha',hb'] at hh
    exact not_lt_of_ge hh ‹T.key v < T.key w›

theorem grouped_guide_short (T : LevelTree V Y) (base : ℤ) (g : ℕ) (l : List (CopyId V))
    (hbottom : ∀ x ∈ l, T.At base x.node) (i : ℕ) {u : V}
    (hu : u ∈ (groupedRouting T base g).active l i)
    (w : List V) (hw : w.Nodup) (hall : ∀ v, v ∈ w) (ho : w.Pairwise fun a b => T.key a ≤ T.key b) :
    ((groupedRouting T base g).guideRead l T.point T.key i u).length ≤ listCycleLength (w.map T.point) := by
  have h := ordered_repeat_subtour T.key T.key_inj T.point T.point_inj hw
    (fun x _ => hall x) ho (grouped_guide_order T base g l hbottom i hu)
  rw [← (groupedRouting T base g).guideRead_map l T.point T.key i u] at h
  exact h

end DeterministicInsertion.Extension
