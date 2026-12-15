module

public import DeterministicInsertion.Ledger

/-! Inserting a finite family of marks in decreasing stage order. -/

@[expose] public section

open Finset
open scoped BigOperators Classical

namespace DeterministicInsertion

variable {ι β κ : Type*} [PseudoMetricSpace β] [LinearOrder κ]

noncomputable def PolygonState.place (lab : ι → β) (key : ι → κ) (p : ι)
    (A : PolygonState ι β) : PolygonState ι β :=
  let l := A.tour.takeWhile (fun q => ¬ key p ≤ key q)
  let r := A.tour.dropWhile (fun q => ¬ key p ≤ key q)
  ⟨A.tour.orderedInsert (fun p q => key p ≤ key q) p,
    fun y => A.credit y + grant lab y p l r⟩

theorem PolygonState.place_mem {lab : ι → β} {key : ι → κ} {A : PolygonState ι β} {x p : ι} :
    p ∈ (A.place lab key x).tour ↔ p = x ∨ p ∈ A.tour :=
  List.mem_orderedInsert _

theorem PolygonState.place_ordered {lab : ι → β} {key : ι → κ} {A : PolygonState ι β} (x : ι)
    (h : A.tour.Pairwise (fun p q => key p ≤ key q)) :
    (A.place lab key x).tour.Pairwise (fun p q => key p ≤ key q) := by
  let _ : Std.Total (fun p q : ι => key p ≤ key q) := ⟨fun _ _ => le_total _ _⟩
  let _ : IsTrans ι (fun p q : ι => key p ≤ key q) := ⟨fun _ _ _ => le_trans⟩
  exact h.orderedInsert x A.tour

theorem PolygonState.place_step {lab : ι → β} {key : ι → κ} {A : PolygonState ι β} {x : ι}
    (hn : A.tour.Nodup) (hx : x ∉ A.tour) : LedgerStep lab A (A.place lab key x) := by
  obtain ⟨tour, credit⟩ := A
  let l := tour.takeWhile (fun q => ¬ key x ≤ key q)
  let r := tour.dropWhile (fun q => ¬ key x ≤ key q)
  have he : l ++ r = tour := List.takeWhile_append_dropWhile
  have hn' : (l ++ r).Nodup := by simpa only [he] using hn
  have hx' : x ∉ l ++ r := by simpa only [he] using hx
  have h := LedgerStep.insert (lab := lab) l r x credit hn' hx'
  rw [he] at h
  simpa only [PolygonState.place, List.orderedInsert_eq_take_drop, PolygonState.tour, PolygonState.credit]
    using h

noncomputable def replay (lab : ι → β) (key : ι → κ) (A : PolygonState ι β) (l : List ι) :
    PolygonState ι β := l.foldl (fun A x => A.place lab key x) A

theorem replay_append (lab : ι → β) (key : ι → κ) (A : PolygonState ι β) (l r : List ι) :
    replay lab key A (l ++ r) = replay lab key (replay lab key A l) r := List.foldl_append

theorem replay_mem {lab : ι → β} {key : ι → κ} (A : PolygonState ι β) (l : List ι) (p : ι) :
    p ∈ (replay lab key A l).tour ↔ p ∈ A.tour ∨ p ∈ l := by
  induction l generalizing A with
  | nil => simp [replay]
  | cons x l ih =>
    change p ∈ (replay lab key (A.place lab key x) l).tour ↔ _
    rw [ih, PolygonState.place_mem, List.mem_cons]
    tauto

theorem replay_ordered {lab : ι → β} {key : ι → κ} (A : PolygonState ι β) (l : List ι)
    (h : A.tour.Pairwise fun p q => key p ≤ key q) :
    (replay lab key A l).tour.Pairwise fun p q => key p ≤ key q := by
  induction l generalizing A with
  | nil => exact h
  | cons x l ih => exact ih _ (PolygonState.place_ordered x h)

theorem replay_perm {lab : ι → β} {key : ι → κ} (A : PolygonState ι β) (l : List ι) :
    List.Perm (replay lab key A l).tour (l ++ A.tour) := by
  induction l generalizing A with
  | nil => exact List.Perm.refl _
  | cons x l ih =>
    change (replay lab key (A.place lab key x) l).tour.Perm (x :: (l ++ A.tour))
    refine (ih _).trans ((List.perm_orderedInsert _ x A.tour |>.append_left l).trans ?_)
    have h : (l ++ [x]).Perm ([x] ++ l) := List.perm_append_comm
    change (l ++ ([x] ++ A.tour)).Perm (x :: (l ++ A.tour))
    rw [← List.append_assoc]
    exact h.append_right A.tour

theorem replay_trace {lab : ι → β} {key : ι → κ} (A : PolygonState ι β) (l : List ι)
    (hA : A.tour.Nodup) (hl : l.Nodup) (hd : ∀ x ∈ l, x ∉ A.tour) :
    LedgerTrace lab A (replay lab key A l) := by
  induction l generalizing A with
  | nil => exact .refl
  | cons x l ih =>
    have hn := List.nodup_cons.mp hl
    have hstep := PolygonState.place_step (lab := lab) (key := key) hA (hd x List.mem_cons_self)
    refine (Relation.ReflTransGen.single hstep).trans (ih _ hstep.nodup hn.2 ?_)
    intro p hp hmem
    rcases PolygonState.place_mem.mp hmem with rfl | h
    · exact hn.1 hp
    · exact hd p (List.mem_cons_of_mem _ hp) h

def byStage (stage : ι → ℤ) (l : List ι) : List ι :=
  l.mergeSort fun a b => stage b ≤ stage a

theorem byStage_perm (stage : ι → ℤ) (l : List ι) : (byStage stage l).Perm l :=
  List.mergeSort_perm _ _

theorem byStage_ordered (stage : ι → ℤ) (l : List ι) :
    (byStage stage l).Pairwise fun a b => stage b ≤ stage a := by
  have h := List.pairwise_mergeSort (le := fun a b : ι => decide (stage b ≤ stage a))
    (fun a b c hab hbc => by
      simp only [decide_eq_true_eq] at hab hbc ⊢
      exact hbc.trans hab)
    (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total _ _) l
  exact h.imp fun h => of_decide_eq_true h

def stagePrefix (stage : ι → ℤ) (l : List ι) (j : ℤ) : List ι :=
  (byStage stage l).takeWhile fun x => j ≤ stage x

private theorem mem_takeWhile_stage {stage : ι → ℤ} {l : List ι}
    (hs : l.Pairwise fun a b => stage b ≤ stage a) {p : ι} {j : ℤ} :
    p ∈ l.takeWhile (fun x => j ≤ stage x) ↔ p ∈ l ∧ j ≤ stage p := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have hx := List.pairwise_cons.mp hs
    by_cases h : j ≤ stage x
    · simp [h, ih hx.2, List.mem_cons]
      constructor
      · rintro (rfl | hp)
        · exact ⟨Or.inl rfl, h⟩
        · exact ⟨Or.inr hp.1, hp.2⟩
      · rintro ⟨rfl | hp, hj⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hp, hj⟩
    · simp only [List.takeWhile_cons, decide_eq_false_iff_not.mpr h, Bool.false_eq_true, ite_false,
        List.not_mem_nil, false_iff]
      rintro ⟨hp, hj⟩
      rcases List.mem_cons.mp hp with rfl | hp
      · exact h hj
      · exact h (hj.trans (hx.1 _ hp))

theorem mem_stagePrefix {stage : ι → ℤ} {l : List ι} {p : ι} {j : ℤ} :
    p ∈ stagePrefix stage l j ↔ p ∈ l ∧ j ≤ stage p := by
  rw [stagePrefix, mem_takeWhile_stage (byStage_ordered stage l), (byStage_perm stage l).mem_iff]

private theorem takeWhile_stage_prefix {stage : ι → ℤ} (l : List ι) {j k : ℤ} (hk : k ≤ j) :
    ∃ r, l.takeWhile (fun x => k ≤ stage x) = l.takeWhile (fun x => j ≤ stage x) ++ r := by
  induction l with
  | nil => exact ⟨[], rfl⟩
  | cons x l ih =>
    by_cases h : j ≤ stage x
    · obtain ⟨r, hr⟩ := ih
      exact ⟨r, by simp only [List.takeWhile_cons, decide_eq_true (hk.trans h), decide_eq_true h,
        ite_true, List.cons_append, hr]⟩
    · exact ⟨(x :: l).takeWhile (fun x => k ≤ stage x), by simp [List.takeWhile_cons, h]⟩

noncomputable def atStage (lab : ι → β) (key : ι → κ) (stage : ι → ℤ) (l : List ι) (j : ℤ) :
    PolygonState ι β := replay lab key PolygonState.empty (stagePrefix stage l j)

theorem atStage_trace {lab : ι → β} {key : ι → κ} {stage : ι → ℤ} {l : List ι} (hl : l.Nodup) (j : ℤ) :
    LedgerTrace lab PolygonState.empty (atStage lab key stage l j) :=
  replay_trace _ _ (by simp [PolygonState.empty])
    (List.Nodup.sublist (List.takeWhile_sublist _) ((byStage_perm stage l).nodup_iff.mpr hl))
    (by simp [PolygonState.empty])

theorem atStage_later {lab : ι → β} {key : ι → κ} {stage : ι → ℤ} {l : List ι} (hl : l.Nodup)
    {j k : ℤ} (hk : k ≤ j) :
    LedgerTrace lab (atStage lab key stage l j) (atStage lab key stage l k) := by
  obtain ⟨r, hr⟩ := takeWhile_stage_prefix (byStage stage l) hk
  change stagePrefix stage l k = stagePrefix stage l j ++ r at hr
  have hn : (stagePrefix stage l k).Nodup :=
    List.Nodup.sublist (List.takeWhile_sublist _) ((byStage_perm stage l).nodup_iff.mpr hl)
  rw [hr] at hn
  have hd := List.nodup_append.mp hn
  unfold atStage
  rw [hr, replay_append]
  refine replay_trace _ _ ((atStage_trace (key := key) (lab := lab) (stage := stage) hl j).nodup (by simp [PolygonState.empty]))
    hd.2.1 ?_
  intro x hx hm
  have hmem := (replay_mem _ _ _).mp hm
  rcases hmem with hm | hm
  · exact List.not_mem_nil hm
  · exact hd.2.2 x hm x hx rfl

theorem atStage_final {lab : ι → β} {key : ι → κ} {stage : ι → ℤ} {l : List ι} (hl : l.Nodup) (j : ℤ) :
    LedgerTrace lab (atStage lab key stage l j) (replay lab key PolygonState.empty (byStage stage l)) := by
  let r := (byStage stage l).dropWhile fun x => j ≤ stage x
  have hr : stagePrefix stage l j ++ r = byStage stage l := List.takeWhile_append_dropWhile
  have hn := (byStage_perm stage l).nodup_iff.mpr hl
  rw [← hr] at hn ⊢
  rw [replay_append]
  have hd := List.nodup_append.mp hn
  refine replay_trace _ _ ((atStage_trace hl j (key := key) (lab := lab) (stage := stage)).nodup
    (by simp [PolygonState.empty])) hd.2.1 ?_
  intro x hx hm
  rcases (replay_mem _ _ _).mp hm with hm | hm
  · exact List.not_mem_nil hm
  · exact hd.2.2 x hm x hx rfl

theorem atStage_mem {lab : ι → β} {key : ι → κ} {stage : ι → ℤ} {l : List ι} {j : ℤ} {p : ι} :
    p ∈ (atStage lab key stage l j).tour ↔ p ∈ l ∧ j ≤ stage p := by
  simp only [atStage, replay_mem, PolygonState.empty, List.not_mem_nil, false_or, mem_stagePrefix]

end DeterministicInsertion
