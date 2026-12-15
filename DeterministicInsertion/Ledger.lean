module

public import DeterministicInsertion.Cost

/-!
# A ledger on marked cyclic polygons

Occurrence identities are distinct even when their labels coincide. Credits are
assigned to labels, while the two neighbors are read relative to an occurrence.
-/

@[expose] public section

open Finset
open scoped BigOperators Classical

namespace DeterministicInsertion

variable {ι β : Type*} [PseudoMetricSpace β]

def around (lab : ι → β) (l r : List ι) : List β := (r ++ l).map lab

omit [PseudoMetricSpace β] in
private theorem headD_append (l r : List β) (x : β) :
    (l ++ r).headD x = l.headD (r.headD x) := by cases l <;> rfl

noncomputable def increment (lab : ι → β) (x : ι) (l r : List ι) : ℝ :=
  let t := around lab l r
  defect (t.reverse.headD (lab x)) (lab x) (t.headD (lab x))

noncomputable def grant (lab : ι → β) (p : β) (x : ι) (l r : List ι) : ℝ :=
  let t := around lab l r
  if p = lab x ∨ p = t.reverse.headD (lab x) ∨ p = t.headD (lab x)
  then increment lab x l r else 0

theorem grant_nonneg (lab : ι → β) (p : β) (x : ι) (l r : List ι) :
    0 ≤ grant lab p x l r := by
  dsimp only [grant]
  split
  · exact defect_nonneg _ _ _
  · exact le_rfl

theorem listCycleLength_rotate (l r : List β) :
    listCycleLength (l ++ r) = listCycleLength (r ++ l) := by
  cases l with
  | nil => simp
  | cons a l =>
    cases r with
    | nil => simp
    | cons b r =>
      simp only [List.cons_append, listCycleLength, List.append_assoc]
      rw [pathFrom_split a b l (r ++ [a]), pathFrom_split b a r (l ++ [b]), add_comm]

theorem increment_eq (lab : ι → β) (x : ι) (l r : List ι) :
    increment lab x l r = listCycleLength ((l ++ x :: r).map lab) - listCycleLength ((l ++ r).map lab) := by
  simp only [List.map_append, List.map_cons]
  rw [listCycleLength_rotate (l.map lab) (lab x :: r.map lab),
    listCycleLength_rotate (l.map lab) (r.map lab)]
  let t := r.map lab ++ l.map lab
  have he : around lab l r = t := List.map_append
  simp only [increment, he, List.cons_append]
  change defect (t.reverse.headD (lab x)) (lab x) (t.headD (lab x)) =
    listCycleLength (lab x :: t) - listCycleLength t
  cases t with
  | nil => simp [defect, listCycleLength, pathFrom]
  | cons a t =>
    rw [show listCycleLength (lab x :: a :: t) = listCycleLength (a :: (t ++ lab x :: [])) by
      exact listCycleLength_rotate [lab x] (a :: t)]
    have h := (listCycleLength_insert_delta a (lab x) t []).symm
    simpa only [List.reverse_cons, headD_append, List.headD_cons, List.headD_nil, List.append_nil] using h

private theorem grant_reverse (lab : ι → β) (p : β) (x : ι) (l r : List ι) :
    grant lab p x r.reverse l.reverse = grant lab p x l r := by
  have hr : around lab r.reverse l.reverse = (around lab l r).reverse := by
    simp only [around, ← List.reverse_append, List.map_reverse]
  simp only [grant, increment, hr, List.reverse_reverse]
  by_cases h : p = lab x ∨ p = (around lab l r).reverse.headD (lab x) ∨
      p = (around lab l r).headD (lab x)
  · have h' : p = lab x ∨ p = (around lab l r).headD (lab x) ∨
        p = (around lab l r).reverse.headD (lab x) := by tauto
    simp only [h, h', ite_true]
    exact defect_reverse _ _ _
  · have h' : ¬ (p = lab x ∨ p = (around lab l r).headD (lab x) ∨
        p = (around lab l r).reverse.headD (lab x)) := by tauto
    simp only [h, h', ite_false]

private theorem grant_at_left (lab : ι → β) (p x : ι) (a b r : List ι) :
    grant lab (lab p) x (a ++ p :: b) r =
      splitCredit (lab p) (lab x) (b.map lab) ((r ++ a).map lab) := by
  simp only [grant, increment, around, List.map_append, List.map_cons, List.reverse_append,
    List.reverse_cons, List.append_assoc, headD_append, List.headD_cons, splitCredit]

private theorem grant_at_right (lab : ι → β) (p x : ι) (l a b : List ι) :
    grant lab (lab p) x l (a ++ p :: b) =
      splitCredit (lab p) (lab x) ((b ++ l).map lab) (a.map lab) := by
  simp only [grant, increment, around, List.map_append, List.map_cons, List.reverse_append,
    List.reverse_cons, List.append_assoc, headD_append, List.headD_cons, splitCredit]

private theorem unique_split {l r a b : List ι} {p : ι} (h : l ++ p :: r = a ++ p :: b)
    (hn : (l ++ p :: r).Nodup) : l = a ∧ r = b := by
  induction l generalizing a with
  | nil =>
    cases a with
    | nil => exact ⟨rfl, (List.cons.inj h).2⟩
    | cons x a =>
      obtain ⟨rfl, he⟩ := List.cons.inj h
      have hm : p ∈ r := by rw [he]; exact List.mem_append_right a List.mem_cons_self
      exact ((List.nodup_cons.mp hn).1 hm).elim
  | cons x l ih =>
    cases a with
    | nil =>
      obtain ⟨rfl, _⟩ := List.cons.inj h
      exact (List.nodup_cons.mp hn).1 (List.mem_append_right l List.mem_cons_self) |>.elim
    | cons y a =>
      obtain ⟨rfl, he⟩ := List.cons.inj h
      obtain ⟨rfl, rfl⟩ := ih he (List.nodup_cons.mp hn).2
      exact ⟨rfl, rfl⟩

private theorem around_step {lab : ι → β} {l r a b a' b' : List ι} {p x : ι}
    (hn : (l ++ r).Nodup) (hn' : (l ++ x :: r).Nodup) (hp : p ∈ l ++ r)
    (h₀ : l ++ r = a ++ p :: b) (h₁ : l ++ x :: r = a' ++ p :: b') :
    ∃ c d : List β, around lab a b = c ++ d ∧ around lab a' b' = c ++ lab x :: d ∧
      grant lab (lab p) x l r = splitCredit (lab p) (lab x) c d := by
  rcases List.mem_append.mp hp with hp | hp
  · obtain ⟨u, v, rfl⟩ := List.append_of_mem hp
    obtain ⟨rfl, rfl⟩ := unique_split ((show (u ++ p :: v) ++ r = u ++ p :: (v ++ r) by
      simp [List.append_assoc]).symm.trans h₀) (by simpa [List.append_assoc] using hn)
    obtain ⟨rfl, rfl⟩ := unique_split ((show (u ++ p :: v) ++ x :: r = u ++ p :: (v ++ x :: r) by
      simp [List.append_assoc]).symm.trans h₁) (by simpa [List.append_assoc] using hn')
    exact ⟨v.map lab, (r ++ u).map lab, by simp only [around, List.append_assoc, List.map_append],
      by simp only [around, List.append_assoc, List.map_append, List.cons_append, List.map_cons],
      grant_at_left lab p x u v r⟩
  · obtain ⟨u, v, rfl⟩ := List.append_of_mem hp
    obtain ⟨rfl, rfl⟩ := unique_split ((show l ++ (u ++ p :: v) = (l ++ u) ++ p :: v by
      simp [List.append_assoc]).symm.trans h₀) (by simpa [List.append_assoc] using hn)
    obtain ⟨rfl, rfl⟩ := unique_split ((show l ++ x :: (u ++ p :: v) = (l ++ x :: u) ++ p :: v by
      simp [List.append_assoc]).symm.trans h₁) (by simpa [List.append_assoc] using hn')
    exact ⟨(v ++ l).map lab, u.map lab, by simp only [around, List.append_assoc, List.map_append],
      by simp only [around, List.append_assoc, List.map_append, List.map_cons],
      grant_at_right lab p x l u v⟩

def Healthy (lab : ι → β) (tour : List ι) (A : β → ℝ) : Prop :=
  ∀ l p r, tour = l ++ p :: r →
    defect (leftNeighbor (lab p) (around lab l r)) (lab p) (rightNeighbor (lab p) (around lab l r)) ≤ A (lab p)

private theorem healthy_reverse {lab : ι → β} {tour : List ι} {A : β → ℝ}
    (h : Healthy lab tour A) : Healthy lab tour.reverse A := by
  intro l p r he
  have h' := congrArg List.reverse he
  simp only [List.reverse_reverse, List.reverse_append, List.reverse_cons,
    List.append_assoc, List.singleton_append] at h'
  have hh := h r.reverse p l.reverse h'
  have hr : around lab r.reverse l.reverse = (around lab l r).reverse := by
    simp only [around, ← List.reverse_append, List.map_reverse]
  rw [hr] at hh
  simpa only [leftNeighbor, List.reverse_reverse, defect_reverse] using hh

omit [PseudoMetricSpace β] in
private theorem neighbor_copy_right (p : β) (l : List β) :
    rightNeighbor p (p :: l) = rightNeighbor p l ∧ leftNeighbor p (p :: l) = leftNeighbor p l := by
  constructor
  · simp [rightNeighbor, firstOther]
  · simp [leftNeighbor, rightNeighbor, firstOther, List.reverse_cons, List.find?_append]

private theorem copied_neighbor_budget {lab : ι → β} {l r : List ι} {x : ι} {A : β → ℝ}
    (h : Healthy lab (l ++ r) A) (hn : 0 ≤ A (lab x))
    (he : (around lab l r).headD (lab x) = lab x) :
    defect (leftNeighbor (lab x) (around lab l r)) (lab x)
      (rightNeighbor (lab x) (around lab l r)) ≤ A (lab x) := by
  cases r with
  | nil =>
    cases l with
    | nil => simpa [around, leftNeighbor, rightNeighbor, firstOther, defect] using hn
    | cons y l =>
      change lab y = lab x at he
      have hb := h [] y l (by simp)
      have hc := neighbor_copy_right (lab y) (l.map lab)
      simp only [around, List.append_nil, List.nil_append, List.map_cons] at hb ⊢
      rw [← he, hc.1, hc.2]
      exact hb
  | cons y r =>
    change lab y = lab x at he
    have hb := h l y r rfl
    have hc := neighbor_copy_right (lab y) ((r ++ l).map lab)
    change defect (leftNeighbor (lab x) (lab y :: (r ++ l).map lab)) (lab x)
      (rightNeighbor (lab x) (lab y :: (r ++ l).map lab)) ≤ _
    rw [← he, hc.1, hc.2]
    exact hb

private theorem new_occurrence_budget {lab : ι → β} {l r : List ι} {x : ι} {A : β → ℝ}
    (h : Healthy lab (l ++ r) A) (hn : 0 ≤ A (lab x)) :
    defect (leftNeighbor (lab x) (around lab l r)) (lab x) (rightNeighbor (lab x) (around lab l r)) ≤
      A (lab x) + grant lab (lab x) x l r := by
  by_cases hr : (around lab l r).headD (lab x) = lab x
  · linarith [copied_neighbor_budget h hn hr, grant_nonneg lab (lab x) x l r]
  by_cases hl : (around lab l r).reverse.headD (lab x) = lab x
  · have hh := healthy_reverse h
    rw [List.reverse_append] at hh
    have he : around lab r.reverse l.reverse = (around lab l r).reverse := by
      simp only [around, ← List.reverse_append, List.map_reverse]
    have hb := copied_neighbor_budget (l := r.reverse) (r := l.reverse) hh hn (he.symm ▸ hl)
    rw [he] at hb
    change defect (rightNeighbor (lab x) (around lab l r).reverse.reverse) (lab x)
      (rightNeighbor (lab x) (around lab l r).reverse) ≤ _ at hb
    rw [List.reverse_reverse, defect_reverse (rightNeighbor (lab x) (around lab l r).reverse)
      (lab x) (rightNeighbor (lab x) (around lab l r))] at hb
    exact hb.trans (by linarith [grant_nonneg lab (lab x) x l r])
  · have hh (t : List β) (h : t.headD (lab x) ≠ lab x) : rightNeighbor (lab x) t = t.headD (lab x) := by
      cases t with
      | nil => exact (h rfl).elim
      | cons a t => exact by simp [rightNeighbor, firstOther, show a ≠ lab x from h]
    change defect (rightNeighbor (lab x) (around lab l r).reverse) (lab x)
      (rightNeighbor (lab x) (around lab l r)) ≤ _
    rw [hh _ hl, hh _ hr]
    simp only [grant, increment, true_or, ite_true]
    linarith

theorem Healthy.insert {lab : ι → β} {l r : List ι} {x : ι} {A : β → ℝ}
    (h : Healthy lab (l ++ r) A) (hA : ∀ p, 0 ≤ A p)
    (hn : (l ++ r).Nodup) (hn' : (l ++ x :: r).Nodup) :
    Healthy lab (l ++ x :: r) (fun p => A p + grant lab p x l r) := by
  intro a p b he
  by_cases hp : p = x
  · subst p
    obtain ⟨rfl, rfl⟩ := unique_split he hn'
    exact new_occurrence_budget h (hA _)
  have hm : p ∈ l ++ r := by
    have hmem : p ∈ l ++ x :: r := he.symm ▸ List.mem_append_right a List.mem_cons_self
    simpa [List.mem_append, List.mem_cons, hp] using hmem
  obtain ⟨c, d, hcd⟩ := List.append_of_mem hm
  obtain ⟨u, v, h0, h1, hcredit⟩ := around_step (lab := lab) hn hn' hm hcd he
  have hb := h c p d hcd
  rw [h0] at hb
  dsimp only
  rw [h1, hcredit]
  exact (neighbor_defect_step (lab p) (lab x) u v).trans (add_le_add hb le_rfl)

theorem grant_total_le (lab : ι → β) (x : ι) (l r : List ι) (S : Finset β) :
    ∑ p ∈ S, grant lab p x l r ≤ 3 * increment lab x l r := by
  classical
  let t := around lab l r
  let K := ({lab x, t.reverse.headD (lab x), t.headD (lab x)} : Finset β)
  have he (p : β) : grant lab p x l r = if p ∈ K then increment lab x l r else 0 := by
    simp only [grant, K, t, mem_insert, mem_singleton]
  simp_rw [he, ← sum_filter]
  rw [sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (defect_nonneg _ _ _)
  have hk : K.card ≤ 3 := by
    have h₀ := card_insert_le (lab x) ({t.reverse.headD (lab x), t.headD (lab x)} : Finset β)
    have h₁ := card_insert_le (t.reverse.headD (lab x)) ({t.headD (lab x)} : Finset β)
    rw [card_singleton] at h₁
    change K.card ≤ _ at h₀
    omega
  exact_mod_cast (Finset.card_le_card fun p hp => (mem_filter.mp hp).2).trans hk

structure PolygonState (ι β : Type*) where
  tour : List ι
  credit : β → ℝ

def PolygonState.empty : PolygonState ι β := ⟨[], fun _ => 0⟩

inductive LedgerStep (lab : ι → β) : PolygonState ι β → PolygonState ι β → Prop
  | insert (l r : List ι) (x : ι) (A : β → ℝ) :
    (l ++ r).Nodup → x ∉ l ++ r →
    LedgerStep lab ⟨l ++ r, A⟩ ⟨l ++ x :: r, fun p => A p + grant lab p x l r⟩

abbrev LedgerTrace (lab : ι → β) := Relation.ReflTransGen (LedgerStep lab)

theorem LedgerStep.nodup {lab : ι → β} {a b : PolygonState ι β} (h : LedgerStep lab a b) :
    b.tour.Nodup := by
  obtain ⟨l, r, x, A, hn, hx⟩ := h
  have hp : (l ++ x :: r).Perm (x :: (l ++ r)) :=
    (show (l ++ x :: r).Perm ((x :: r) ++ l) from List.perm_append_comm).trans
      (List.Perm.cons x List.perm_append_comm)
  exact hp.nodup_iff.mpr (List.nodup_cons.mpr ⟨hx, hn⟩)

theorem LedgerTrace.nodup {lab : ι → β} {a b : PolygonState ι β} (h : LedgerTrace lab a b)
    (ha : a.tour.Nodup) : b.tour.Nodup := by
  cases h with
  | refl => exact ha
  | tail _ h => exact h.nodup

theorem LedgerStep.mem {lab : ι → β} {a b : PolygonState ι β} (h : LedgerStep lab a b)
    {x : ι} (hx : x ∈ a.tour) : x ∈ b.tour := by
  obtain ⟨l, r, y, A, hn, hy⟩ := h
  simp only [List.mem_append, List.mem_cons] at hx ⊢
  tauto

theorem LedgerTrace.mem {lab : ι → β} {a b : PolygonState ι β} (h : LedgerTrace lab a b)
    {x : ι} (hx : x ∈ a.tour) : x ∈ b.tour := by
  induction h with
  | refl => exact hx
  | tail _ h ih => exact h.mem ih

theorem LedgerTrace.credit_le {lab : ι → β} {a b : PolygonState ι β} (h : LedgerTrace lab a b)
    (p : β) : a.credit p ≤ b.credit p := by
  induction h with
  | refl => exact le_rfl
  | tail _ h ih =>
    obtain ⟨l, r, x, A, hn, hx⟩ := h
    exact ih.trans (le_add_of_nonneg_right (grant_nonneg lab p x l r))

theorem LedgerTrace.healthy {lab : ι → β} {a b : PolygonState ι β} (h : LedgerTrace lab a b)
    (ha : Healthy lab a.tour a.credit) (hn : ∀ p, 0 ≤ a.credit p) : Healthy lab b.tour b.credit := by
  induction h with
  | refl => exact ha
  | tail h₀ h ih =>
    have hpos := fun p => (hn p).trans (LedgerTrace.credit_le h₀ p)
    obtain ⟨l, r, x, A, ha', hx⟩ := h
    exact ih.insert hpos ha' (LedgerStep.insert (lab := lab) l r x A ha' hx).nodup

theorem empty_healthy (lab : ι → β) :
    Healthy lab (PolygonState.empty : PolygonState ι β).tour (PolygonState.empty : PolygonState ι β).credit := by
  intro l p r he
  change [] = _ at he
  exact (List.not_mem_nil (a := p) (he.symm ▸ List.mem_append_right l List.mem_cons_self)).elim

theorem LedgerTrace.total_le {lab : ι → β} {a b : PolygonState ι β} (h : LedgerTrace lab a b)
    (S : Finset β) :
    ∑ p ∈ S, b.credit p ≤ (∑ p ∈ S, a.credit p) +
      3 * (listCycleLength (b.tour.map lab) - listCycleLength (a.tour.map lab)) := by
  induction h with
  | refl => simp
  | tail _ h ih =>
    obtain ⟨l, r, x, A, hn, hx⟩ := h
    dsimp only [PolygonState.credit, PolygonState.tour] at ih ⊢
    rw [sum_add_distrib]
    have h₀ := grant_total_le lab x l r S
    rw [increment_eq] at h₀
    linarith

theorem LedgerTrace.around_occurrence {lab : ι → β} {a b : PolygonState ι β}
    (h : LedgerTrace lab a b) {l r : List ι} {p : ι} (he : a.tour = l ++ p :: r) :
    ∃ l' r', b.tour = l' ++ p :: r' ∧
      InsertAround (lab p) (around lab l r) (around lab l' r') (b.credit (lab p) - a.credit (lab p)) := by
  induction h with
  | refl => exact ⟨l, r, he, by rw [sub_self]; exact .refl⟩
  | tail _ h ih =>
    obtain ⟨u, v, huv, htrack⟩ := ih
    have hnew := h.nodup
    obtain ⟨c, d, x, A, hn, hx⟩ := h
    have hm : p ∈ c ++ d := by
      change c ++ d = _ at huv
      rw [huv]
      exact List.mem_append_right u List.mem_cons_self
    have he' : p ∈ c ++ x :: d := (LedgerStep.insert (lab := lab) c d x A hn hx).mem hm
    obtain ⟨u', v', hu'⟩ := List.append_of_mem he'
    obtain ⟨w, z, hw, hz, hcredit⟩ := around_step (lab := lab) hn hnew hm huv hu'
    refine ⟨u', v', hu', ?_⟩
    rw [hw] at htrack
    rw [hz]
    have hs := InsertAround.insert (lab x) htrack
    convert hs using 1
    dsimp only [PolygonState.credit]
    rw [hcredit]
    ring

theorem InsertAround.reversed {p : β} {a b : List β} {c : ℝ} (h : InsertAround p a b c) :
    InsertAround p a.reverse b.reverse c := by
  induction h with
  | refl => exact .refl
  | @insert l r c x h ih =>
    rw [List.reverse_append, List.reverse_cons, List.append_assoc, List.singleton_append]
    rw [List.reverse_append] at ih
    rw [← splitCredit_reverse p x l r]
    exact .insert x ih

theorem LedgerTrace.account_left {lab : ι → β} {a b : PolygonState ι β}
    (h : LedgerTrace lab a b) (hhealthy : Healthy lab a.tour a.credit) (hpos : ∀ p, 0 ≤ a.credit p)
    {l r l' r' : List ι} {p : ι} (he : a.tour = l ++ p :: r) (he' : b.tour = l' ++ p :: r')
    (hn : a.tour.Nodup) :
    let ref := leftNeighbor (lab p) (around lab l r)
    defect ref (leftNeighbor (lab p) (around lab l' r')) (lab p) ≤ b.credit (lab p) ∧
      defect ref (lab p) (rightNeighbor (lab p) (around lab l' r')) ≤ b.credit (lab p) := by
  obtain ⟨u, v, huv, htrack⟩ := h.around_occurrence he
  have hnv := h.nodup hn
  rw [huv] at hnv
  obtain ⟨rfl, rfl⟩ := unique_split (huv.symm.trans he') hnv
  have hh := account_at_letter htrack (hhealthy l p r he) (hpos _)
  simpa only [add_sub_cancel] using hh

theorem LedgerTrace.account_right {lab : ι → β} {a b : PolygonState ι β}
    (h : LedgerTrace lab a b) (hhealthy : Healthy lab a.tour a.credit) (hpos : ∀ p, 0 ≤ a.credit p)
    {l r l' r' : List ι} {p : ι} (he : a.tour = l ++ p :: r) (he' : b.tour = l' ++ p :: r')
    (hn : a.tour.Nodup) :
    let ref := rightNeighbor (lab p) (around lab l r)
    defect ref (rightNeighbor (lab p) (around lab l' r')) (lab p) ≤ b.credit (lab p) ∧
      defect ref (lab p) (leftNeighbor (lab p) (around lab l' r')) ≤ b.credit (lab p) := by
  obtain ⟨u, v, huv, htrack⟩ := h.around_occurrence he
  have hnv := h.nodup hn
  rw [huv] at hnv
  obtain ⟨rfl, rfl⟩ := unique_split (huv.symm.trans he') hnv
  have hbase := hhealthy l p r he
  rw [← defect_reverse] at hbase
  have hh := account_at_letter htrack.reversed (by simpa [leftNeighbor] using hbase) (hpos _)
  simp only [leftNeighbor, List.reverse_reverse, add_sub_cancel] at hh
  exact hh

end DeterministicInsertion
