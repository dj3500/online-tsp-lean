module

public import DeterministicInsertion.Extensions.ArrayLayout

/-! Whole-stream state: sealed intervals never change, and the open interval can
be recomputed from its currently visible requests. -/

@[expose] public section

open Finset
open scoped BigOperators Classical

namespace DeterministicInsertion.Extension

noncomputable def scaleBand (L : ℝ) : Option ℤ :=
  if h : 0 < L then
    let k := roundUp L h
    some (if scale k = L then k else k - 1)
  else none

theorem scaleBand_none {L : ℝ} : scaleBand L = none ↔ L ≤ 0 := by
  by_cases h : 0 < L <;> simp [scaleBand,h,not_le_of_gt,le_of_not_gt]

theorem scaleBand_spec {L : ℝ} {j : ℤ} (h : scaleBand L = some j) :
    scale j ≤ L ∧ L < scale (j+1) := by
  by_cases hp : 0 < L
  · rw [scaleBand, dite_eq_left hp] at h
    let k := roundUp L hp
    have hs := roundUp_spec L hp
    change some (if scale k = L then k else k-1) = some j at h
    by_cases he : scale k = L
    · have hkj := Option.some.inj (by simpa only [ite_eq_left he] using h)
      rw [← hkj, ← he]
      exact ⟨le_rfl,scale_strictMono (by omega)⟩
    · have hkj := Option.some.inj (by simpa only [ite_eq_right he] using h)
      rw [← hkj,sub_add_cancel]
      exact ⟨hs.1.le,lt_of_le_of_ne hs.2 (Ne.symm he)⟩
  · simp [scaleBand,hp] at h

theorem scaleBand_eq {L : ℝ} {j : ℤ} (hlo : scale j ≤ L) (hhi : L < scale (j+1)) :
    scaleBand L = some j := by
  cases he : scaleBand L with
  | none => exact ((not_lt_of_ge (scaleBand_none.mp he)) ((scale_pos j).trans_le hlo)).elim
  | some k =>
    obtain ⟨ha,hb⟩ := scaleBand_spec he
    have hk : k = j := by
      rcases lt_trichotomy k j with h | h | h
      · exact (not_lt_of_ge ((scale_strictMono.monotone (by omega : k+1 ≤ j)).trans hlo)) hb |>.elim
      · exact h
      · exact (not_lt_of_ge ((scale_strictMono.monotone (by omega : j+1 ≤ k)).trans ha)) hhi |>.elim
    rw [hk]

theorem scaleBand_mono {L M : ℝ} {j k : ℤ} (h : L ≤ M)
    (hj : scaleBand L = some j) (hk : scaleBand M = some k) : j ≤ k := by
  by_contra! h'
  exact (not_lt_of_ge ((scale_strictMono.monotone (by omega : k+1 ≤ j)).trans
    ((scaleBand_spec hj).1.trans h))) (scaleBand_spec hk).2

noncomputable def reservation (g s : ℕ) (b : Batch) : ℕ :=
  rootCopyBound g * branchCount g ^ batchDepth g (b.capacity s)

theorem reservation_used_irrel (g s : ℕ) (b : Batch) (n : ℕ) :
    reservation g s {b with used := n} = reservation g s b := rfl

structure StreamState (α : Type*) where
  initial : ℕ
  sealed : Layout α
  active : Layout α
  batches : List Batch

namespace StreamState

variable {α : Type*}

def empty : StreamState α := ⟨0, [], [], []⟩

def used (a : StreamState α) : ℕ := (a.batches.head?.map Batch.used).getD 0

def offsetWith (size : Batch → ℕ) (a : StreamState α) : ℕ :=
  a.initial + (a.batches.tail.map size).sum

noncomputable def baseAddress (g s : ℕ) (a : StreamState α) : ℕ :=
  a.initial + (a.batches.tail.map (reservation g s)).sum

noncomputable def reserved (g s : ℕ) (a : StreamState α) : ℕ :=
  a.initial + (a.batches.map (reservation g s)).sum

def layoutWith (size : Batch → ℕ) (a : StreamState α) : Layout α :=
  a.sealed ++ a.active.shift (a.offsetWith size)

noncomputable def layout (g s : ℕ) (a : StreamState α) : Layout α :=
  a.sealed ++ a.active.shift (a.baseAddress g s)

def zeroStep (a : StreamState α) (x : α) : StreamState α :=
  ⟨a.initial + 1, a.sealed ++ [(a.initial,x)], [], []⟩

def launchWith (size : Batch → ℕ) (a : StreamState α) (b : Batch) (r : Layout α) : StreamState α :=
  ⟨a.initial, a.layoutWith size, r, b :: a.batches⟩

noncomputable def launch (g s : ℕ) (a : StreamState α) (b : Batch) (r : Layout α) : StreamState α :=
  ⟨a.initial, a.layout g s, r, b :: a.batches⟩

def grow (a : StreamState α) (b : Batch) (rest : List Batch) (r : Layout α) : StreamState α :=
  ⟨a.initial, a.sealed, r, b :: rest⟩

def stepWith (size : Batch → ℕ) (s : ℕ) (read : Batch → Layout α) (a : StreamState α) (x : α) :
    Option ℤ → StreamState α
  | none => a.zeroStep x
  | some j =>
    match a.batches with
    | [] => a.launchWith size (newBatch j) (read (newBatch j))
    | b :: rest =>
      if b.level = j then
        if b.used < b.capacity s then
          let b' := {b with used := b.used + 1}
          a.grow b' rest (read b')
        else
          let b' : Batch := ⟨j, b.number + 1, 1⟩
          a.launchWith size b' (read b')
      else a.launchWith size (newBatch j) (read (newBatch j))

theorem stepWith_congr (size : Batch → ℕ) (s : ℕ) (l r : Batch → Layout α)
    (a : StreamState α) (x : α) (j : Option ℤ) (h : ∀ b, j = some b.level → l b = r b) :
    a.stepWith size s l x j = a.stepWith size s r x j := by
  cases j with
  | none => rfl
  | some j =>
    simp only [stepWith]
    cases a.batches with
    | nil => rw [h (newBatch j) rfl]
    | cons b rest =>
      simp only
      by_cases hj : b.level = j
      · by_cases hf : b.used < b.capacity s
        · simp only [ite_eq_left hj, ite_eq_left hf]
          rw [h {b with used := b.used + 1} (by simp [hj])]
        · simp only [ite_eq_left hj, ite_eq_right hf]
          rw [h ⟨j,b.number+1,1⟩ rfl]
      · simp only [ite_eq_right hj]
        rw [h (newBatch j) rfl]

noncomputable def step (g s : ℕ) (read : Batch → Layout α) (a : StreamState α) (x : α) (j : Option ℤ) :
    StreamState α := a.stepWith (reservation g s) s read x j

theorem step_some (g s : ℕ) (read : Batch → Layout α) (a : StreamState α) (x : α) (j : ℤ) :
    a.step g s read x (some j) =
      match a.batches with
      | [] => a.launch g s (newBatch j) (read (newBatch j))
      | b :: rest =>
        if b.level = j then
          if b.used < b.capacity s then
            let b' := {b with used := b.used + 1}
            a.grow b' rest (read b')
          else
            let b' : Batch := ⟨j, b.number + 1, 1⟩
            a.launch g s b' (read b')
        else a.launch g s (newBatch j) (read (newBatch j)) := rfl

theorem step_schedule (g s : ℕ) (read : Batch → Layout α) (a : StreamState α) (x : α) (j : ℤ) :
    (a.step g s read x (some j)).batches = scheduleStep s j a.batches := by
  rw [step_some]
  cases h : a.batches with
  | nil => simp [launch,scheduleStep,h]
  | cons b r =>
    by_cases he : b.level = j <;> by_cases hu : b.used < b.capacity s <;>
      simp [launch,grow,scheduleStep,h,he,hu]

end StreamState

variable {α : Type*} [MetricSpace α] [DecidableEq α]

noncomputable def guideLength (xs : List α) : ℝ := listCycleLength (onlineTour xs)

noncomputable def guideBand (xs : List α) : Option ℤ := scaleBand (guideLength xs)

def suffix (xs : List α) (m : ℕ) : List α := xs.drop (xs.length - m)

def suffixSites (xs : List α) (m : ℕ) : List {x : α // x ∈ xs} :=
  (suffix xs m).attach.map fun x => ⟨x.1, (List.drop_sublist ..).subset x.2⟩

omit [MetricSpace α] [DecidableEq α] in
@[simp] theorem suffixSites_values (xs : List α) (m : ℕ) :
    (suffixSites xs m).map Subtype.val = suffix xs m := by
  rw [suffixSites,List.map_map]
  change (suffix xs m).attach.map (fun x => id x.1) = _
  rw [List.attach_map_val,List.map_id]

omit [MetricSpace α] [DecidableEq α] in
@[simp] theorem suffixSites_length (xs : List α) (m : ℕ) : (suffixSites xs m).length = min m xs.length := by
  have h := congrArg List.length (suffixSites_values xs m)
  rw [List.length_map] at h
  rw [h,suffix,List.length_drop]
  omega

omit [MetricSpace α] [DecidableEq α] in
theorem suffixSites_grow (xs : List α) (m : ℕ) (x : α) (hm : m ≤ xs.length) :
    (suffixSites xs m).map (fun p => (⟨p.1, List.mem_append_left [x] p.2⟩ :
      {p : α // p ∈ xs ++ [x]})) <+: suffixSites (xs ++ [x]) (m+1) := by
  have hs : suffix (xs ++ [x]) (m+1) = suffix xs m ++ [x] := by
    unfold suffix
    rw [List.length_append,List.length_singleton,show xs.length+1-(m+1)=xs.length-m by omega,
      List.drop_append_of_le_length (Nat.sub_le ..)]
  let pre := (suffixSites xs m).map (fun p => (⟨p.1,List.mem_append_left [x] p.2⟩ :
    {p : α // p ∈ xs ++ [x]}))
  let full := suffixSites (xs ++ [x]) (m+1)
  let extra : {p : α // p ∈ xs ++ [x]} := ⟨x, List.mem_append_right _ List.mem_cons_self⟩
  have he : full = pre ++ [extra] := by
    apply (List.map_inj_right (fun _ _ h => Subtype.ext h)).mp
    rw [show full.map Subtype.val = suffix (xs ++ [x]) (m+1) from suffixSites_values ..,
      List.map_append]
    have hp : pre.map Subtype.val = suffix xs m := by
      unfold pre
      rw [List.map_map]
      exact suffixSites_values ..
    rw [hp,hs]
    rfl
  change pre <+: full
  rw [he]
  exact List.prefix_append _ _

noncomputable def rebuildBatch (g s : ℕ) (xs : List α) (b : Batch) : Layout α :=
  if hne : xs ≠ [] then
    (snapshot xs hne).occupied g (b.capacity s) b.level (suffixSites xs b.used)
  else []

noncomputable def arrayState (q n : ℕ) (xs : List α) : StreamState α :=
  let g := 7*q
  let s := epochGrowth n q
  xs.reverseRecOn StreamState.empty (fun ys x a =>
    a.step g s (rebuildBatch g s (ys ++ [x])) x (guideBand (ys ++ [x])))

theorem arrayState_snoc (q n : ℕ) (xs : List α) (x : α) :
    arrayState q n (xs ++ [x]) = (arrayState q n xs).step (7*q) (epochGrowth n q)
      (rebuildBatch (7*q) (epochGrowth n q) (xs ++ [x])) x (guideBand (xs ++ [x])) := by
  unfold arrayState
  rw [List.reverseRecOn_concat]

end DeterministicInsertion.Extension
