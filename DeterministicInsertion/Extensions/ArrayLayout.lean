module

public import DeterministicInsertion.Extensions.SnapshotBatch

/-! Sorted occupied cells, with an explicit translation from batch-local addresses. -/

@[expose] public section

open scoped Classical

namespace DeterministicInsertion.Extension

abbrev Layout (α : Type*) := List (ℕ × α)

namespace Layout

variable {α : Type*}

def word (l : Layout α) : List α := l.map Prod.snd
def Ordered (l : Layout α) : Prop := l.Pairwise fun a b => a.1 < b.1
def Fits (l : Layout α) (n : ℕ) : Prop := ∀ p ∈ l, p.1 < n
def shift (k : ℕ) (l : Layout α) : Layout α := l.map fun p => (k + p.1, p.2)

@[simp] theorem word_shift (k : ℕ) (l : Layout α) : (l.shift k).word = l.word := by
  simp [word, shift, List.map_map, Function.comp_def]

@[simp] theorem word_append (l r : Layout α) : (l ++ r).word = l.word ++ r.word := List.map_append

theorem ordered_join {l r : Layout α} {k : ℕ} (hl : l.Ordered) (hf : l.Fits k)
    (hr : r.Ordered) : (l ++ r.shift k).Ordered := by
  refine List.pairwise_append.mpr ⟨hl, List.pairwise_map.mpr (hr.imp fun h => Nat.add_lt_add_left h k), ?_⟩
  intro a ha b hb
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp hb
  exact (hf a ha).trans_le (Nat.le_add_right ..)

theorem fits_join {l r : Layout α} {k m : ℕ} (hl : l.Fits k) (hr : r.Fits m) :
    (l ++ r.shift k).Fits (k + m) := by
  intro a ha
  rcases List.mem_append.mp ha with ha | ha
  · exact (hl a ha).trans_le (Nat.le_add_right ..)
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
    exact Nat.add_lt_add_left (hr _ hp) _

theorem extend_shift {l r : Layout α} (h : l ⊆ r) (k : ℕ) : l.shift k ⊆ r.shift k := by
  intro a ha
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
  exact List.mem_map_of_mem (h hp)

end Layout

theorem filterMap_order {A B : Type*} (f : A → Option B) (R : B → B → Prop) {l : List A}
    (h : l.Pairwise (fun a b => ∀ x ∈ f a, ∀ y ∈ f b, R x y)) :
    (l.filterMap f).Pairwise R := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a r ih =>
    obtain ⟨ha, hr⟩ := List.pairwise_cons.mp h
    cases he : f a with
    | none => simpa only [List.filterMap_cons_none he] using ih hr
    | some x =>
      rw [List.filterMap_cons_some he]
      refine List.pairwise_cons.mpr ⟨?_, ih hr⟩
      intro y hy
      obtain ⟨b, hb, hy⟩ := List.mem_filterMap.mp hy
      exact ha b hb x he y hy

variable {α : Type*} [MetricSpace α] [DecidableEq α]

namespace Snapshot

variable {xs : List α} (P : Snapshot xs)

noncomputable def occupied (g N : ℕ) (j : ℤ) (batch : List P.Request) : Layout α :=
  (P.batchPlacements g N j batch).filterMap fun a =>
    (batch[a.1.serial]?).map fun x => (a.2, x.val)

omit [DecidableEq α] in
theorem occupied_word (g N : ℕ) (j : ℤ) (batch : List P.Request) :
    (P.occupied g N j batch).word = P.batchRead g N j batch := by
  rw [Layout.word, occupied, List.map_filterMap, batchRead]
  refine List.filterMap_congr fun a _ => ?_
  cases batch[a.1.serial]? <;> rfl

omit [DecidableEq α] in
theorem occupied_ordered (g N : ℕ) (j : ℤ) (batch : List P.Request) :
    (P.occupied g N j batch).Ordered := by
  refine filterMap_order _ _ ((P.batchPlacements_sorted g N j batch).imp ?_)
  intro a b hab x hx y hy
  cases ha : batch[a.1.serial]? with
  | none => simp [ha] at hx
  | some p =>
    cases hb : batch[b.1.serial]? with
    | none => simp [hb] at hy
    | some q =>
      have hx' : (a.2, p.val) = x := Option.some.inj (by simpa only [ha, Option.map_some] using Option.mem_def.mp hx)
      have hy' : (b.2, q.val) = y := Option.some.inj (by simpa only [hb, Option.map_some] using Option.mem_def.mp hy)
      rwa [← hx', ← hy']

theorem occupied_fits {g N : ℕ} (hg : 0 < g) (hN : 0 < N) (j : ℤ) (batch : List P.Request)
    (hb : batch.length ≤ N) (hlo : scale j ≤ P.offline.length) (hhi : P.offline.length < scale (j+1)) :
    (P.occupied g N j batch).Fits (rootCopyBound g * branchCount g ^ batchDepth g N) := by
  intro a ha
  obtain ⟨p, hp, he⟩ := List.mem_filterMap.mp ha
  cases h : batch[p.1.serial]? with
  | none => simp [h] at he
  | some x =>
    have h' : (p.2, x.val) = a := Option.some.inj (by simpa only [h, Option.map_some] using he)
    rw [← h']
    exact P.batchPlacements_bound hg hN j batch hb hlo hhi hp

theorem occupied_extend {ys : List α} (Q : Snapshot ys) (h : xs <+: ys)
    (g N : ℕ) (j : ℤ) {l : List P.Request} {r : List Q.Request}
    (hb : l.map (fun x => (⟨x.1,h.sublist.subset x.2⟩ : Q.Request)) <+: r)
    (hhi : Q.offline.length < scale (j+1)) :
    P.occupied g N j l ⊆ Q.occupied g N j r := by
  intro a ha
  obtain ⟨p, hp, he⟩ := List.mem_filterMap.mp ha
  let f := (onlineCore_extends h P.core Q.core).node
  have hr := P.batchPlacements_extend Q h g N j hb hhi hp
  refine List.mem_filterMap.mpr ⟨(p.1.map f,p.2),hr,?_⟩
  change (r[p.1.serial]?).map _ = _
  obtain ⟨tail,ht⟩ := hb
  rw [← ht]
  cases hl : l[p.1.serial]? with
  | none => simp [hl] at he
  | some x =>
    have hi : p.1.serial < l.length := by
      by_contra! h
      simp [List.getElem?_eq_none h] at hl
    rw [List.getElem?_append_left (by simpa using hi), List.getElem?_map, hl]
    simpa only [hl,Option.map_some] using he

end Snapshot

end DeterministicInsertion.Extension
