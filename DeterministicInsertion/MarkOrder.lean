module

public import DeterministicInsertion.Stages

/-! Closed time intervals determine which distinct labels can be neighbors. -/

@[expose] public section

open Set
open scoped Classical

namespace DeterministicInsertion

variable {ι β : Type*}

private theorem findOther_suffix {p a : β} (hpa : a ≠ p) (l r : List β)
    (h : ∀ b ∈ l, b = p ∨ b = a) : rightNeighbor p (l ++ a :: r) = a := by
  induction l with
  | nil => simp [rightNeighbor, firstOther, hpa]
  | cons b l ih =>
    rcases h b List.mem_cons_self with rfl | rfl
    · simpa [rightNeighbor, firstOther] using ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    · simp [rightNeighbor, firstOther, hpa]

theorem rightNeighbor_of_marks (lab : ι → β) (time : ι → ℝ) {l r : List ι} {p x : ι}
    (hs : (l ++ p :: r).Pairwise (fun a b => time a ≤ time b)) (hx : x ∈ l ++ p :: r)
    (hlt : time p < time x) (hneq : lab x ≠ lab p)
    (h : ∀ m ∈ l ++ p :: r, time m ∈ uIcc (time p) (time x) → lab m = lab p ∨ lab m = lab x) :
    rightNeighbor (lab p) (around lab l r) = lab x := by
  have hr : x ∈ r := by
    rcases List.mem_append.mp hx with hx | hx
    · exact (not_le_of_gt hlt ((List.pairwise_append.mp hs).2.2 x hx p List.mem_cons_self)).elim
    · exact (List.mem_cons.mp hx).resolve_left (fun he => (lt_irrefl _ (he ▸ hlt)))
  obtain ⟨a, b, rfl⟩ := List.append_of_mem hr
  have hh := List.pairwise_cons.mp (List.pairwise_append.mp hs).2.1
  have hab := (List.pairwise_append.mp hh.2).2.2
  simp only [around, List.append_assoc, List.cons_append, List.map_append, List.map_cons]
  refine findOther_suffix hneq _ _ fun y hy => ?_
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hy
  have hmr := List.mem_append_left (x :: b) hm
  exact h m (List.mem_append_right l (List.mem_cons_of_mem _ hmr))
    (mem_uIcc.mpr (Or.inl ⟨hh.1 m hmr, hab _ hm x List.mem_cons_self⟩))

theorem leftNeighbor_of_marks (lab : ι → β) (time : ι → ℝ) {l r : List ι} {p x : ι}
    (hs : (l ++ p :: r).Pairwise (fun a b => time a ≤ time b)) (hx : x ∈ l ++ p :: r)
    (hlt : time x < time p) (hneq : lab x ≠ lab p)
    (h : ∀ m ∈ l ++ p :: r, time m ∈ uIcc (time p) (time x) → lab m = lab p ∨ lab m = lab x) :
    leftNeighbor (lab p) (around lab l r) = lab x := by
  have hr : x ∈ l := by
    rcases List.mem_append.mp hx with hx | hx
    · exact hx
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact (lt_irrefl _ hlt).elim
      · exact (not_le_of_gt hlt ((List.pairwise_cons.mp (List.pairwise_append.mp hs).2.1).1 _ hx)).elim
  obtain ⟨a, b, rfl⟩ := List.append_of_mem hr
  have hh := List.pairwise_append.mp hs
  have hxb := (List.pairwise_cons.mp (List.pairwise_append.mp hh.1).2.1).1
  have hb (m : ι) (hm : m ∈ b) := List.mem_append_right a (List.mem_cons_of_mem x hm)
  simp only [leftNeighbor, around, List.reverse_append, List.reverse_cons,
    List.append_assoc, List.singleton_append, List.map_append, List.map_cons]
  refine findOther_suffix hneq _ _ fun y hy => ?_
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hy)
  exact h m (List.mem_append_left _ (hb m hm))
    (mem_uIcc.mpr (Or.inr ⟨hxb m hm, hh.2.2 _ (hb m hm) p List.mem_cons_self⟩))

end DeterministicInsertion
