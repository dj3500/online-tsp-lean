module

public import DeterministicInsertion.Extensions.RoutedOrder

/-! Sorting first by a group and then within the group is a single lexicographic sort. -/

@[expose] public section

open scoped Classical

namespace DeterministicInsertion.Extension

theorem group_sort {α G K D : Type*} [DecidableEq G] [LinearOrder K] [LinearOrder D]
    (group : α → G) (key : G → K) (localKey : α → D)
    (l : List α) (gl : List G) (hl : l.Nodup) (hg : gl.Pairwise (fun a b => key a < key b))
    (hc : ∀ x ∈ l, group x ∈ gl)
    (hi : Set.InjOn (fun a => toLex (key (group a), localKey a)) {x | x ∈ l}) :
    sortOn (fun a => toLex (key (group a), localKey a)) l =
      gl.flatMap (fun g => sortOn localKey (l.filter (fun x => group x = g))) := by
  let k := fun a => toLex (key (group a), localKey a)
  let block := fun g => sortOn localKey (l.filter (fun x => group x = g))
  have hgmem {g : G} {x : α} : x ∈ block g ↔ x ∈ l ∧ group x = g := by
    rw [show block g = sortOn localKey (l.filter (fun x => group x = g)) from rfl,
      (sortOn_perm ..).mem_iff, List.mem_filter, decide_eq_true_eq]
  have hmem {x : α} : x ∈ gl.flatMap block ↔ x ∈ l := by
    rw [List.mem_flatMap]
    exact ⟨fun ⟨g, hg, hx⟩ => (hgmem.mp hx).1, fun hx => ⟨group x,hc x hx,hgmem.mpr ⟨hx,rfl⟩⟩⟩
  have hsorted : (gl.flatMap block).Pairwise fun a b => k a ≤ k b := by
    refine List.pairwise_flatMap.mpr ⟨?_, ?_⟩
    · intro g h
      refine (sortOn_ordered localKey (l.filter (fun x => group x = g))).imp_of_mem ?_
      intro a b ha hb h
      have he := (hgmem.mp ha).2.trans (hgmem.mp hb).2.symm
      rcases h.lt_or_eq with h | h
      · exact (Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨congrArg key he,h⟩)).le
      · exact le_of_eq (congrArg toLex (Prod.ext (congrArg key he) h))
    · refine hg.imp fun h a ha b hb => ?_
      have h₀ := (hgmem.mp ha).2
      have h₁ := (hgmem.mp hb).2
      exact (Prod.Lex.toLex_lt_toLex.mpr (Or.inl (by rwa [h₀,h₁]))).le
  have hn : (gl.flatMap block).Nodup := by
    refine List.pairwise_flatMap.mpr ⟨?_, ?_⟩
    · intro g _
      exact (sortOn_perm localKey _).nodup_iff.mpr (hl.filter _)
    · refine hg.imp fun h a ha b hb he => ?_
      subst b
      exact (ne_of_lt h) (congrArg key ((hgmem.mp ha).2.symm.trans (hgmem.mp hb).2))
  have hp := (sortOn_perm k l).trans ((List.perm_ext_iff_of_nodup hl hn).mpr (fun x => hmem.symm))
  exact List.Perm.eq_of_pairwise (le := fun a b => k a ≤ k b)
    (fun a b ha hb h₀ h₁ => hi ((sortOn_perm k l).mem_iff.mp ha) (hmem.mp hb) (le_antisymm h₀ h₁))
    (sortOn_ordered k l) hsorted hp

theorem sortOn_map {α β K : Type*} [LinearOrder K]
    (key : β → K) (f : α → β) (l : List α) :
    (sortOn (key ∘ f) l).map f = sortOn key (l.map f) := by
  unfold sortOn
  exact List.map_mergeSort (fun _ _ _ _ => rfl)

theorem group_perm {α G : Type*} [DecidableEq G] (group : α → G) (l : List α) (gl : List G)
    (hl : l.Nodup) (hg : gl.Nodup) (hc : ∀ x ∈ l, group x ∈ gl) :
    (gl.flatMap fun g => l.filter (fun x => group x = g)).Perm l := by
  let block := fun g => l.filter (fun x => group x = g)
  have hm {g : G} {x : α} : x ∈ block g ↔ x ∈ l ∧ group x = g := by simp [block]
  have hn : (gl.flatMap block).Nodup := by
    refine List.pairwise_flatMap.mpr ⟨fun _ _ => hl.filter _, hg.imp ?_⟩
    intro a b h x hx y hy he
    subst y
    exact h ((hm.mp hx).2.symm.trans (hm.mp hy).2)
  apply (List.perm_ext_iff_of_nodup hn hl).mpr
  intro x
  rw [List.mem_flatMap]
  exact ⟨fun ⟨g, hg, h⟩ => (hm.mp h).1, fun hx => ⟨group x,hc x hx,hm.mpr ⟨hx,rfl⟩⟩⟩

end DeterministicInsertion.Extension
