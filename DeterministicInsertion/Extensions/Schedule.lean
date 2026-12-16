module

public import DeterministicInsertion.Extensions.Epochs

/-! The epoch scheduler reads only the current level and the preceding batch record. -/

@[expose] public section

open Finset
open scoped BigOperators

namespace DeterministicInsertion.Extension

def newBatch (j : ℤ) : Batch := ⟨j,1,1⟩

def Batch.key (b : Batch) : ℤ ×ₗ ℕ := toLex (b.level, b.number)

theorem batch_key_lt {b c : Batch} :
    b.key < c.key ↔ b.level < c.level ∨ b.level = c.level ∧ b.number < c.number :=
  Prod.Lex.toLex_lt_toLex

def scheduleStep (s : ℕ) (j : ℤ) : List Batch → List Batch
  | [] => [newBatch j]
  | b :: rest =>
    if b.level = j then
      if b.used < b.capacity s then {b with used := b.used + 1} :: rest
      else ⟨j, b.number + 1, 1⟩ :: b :: rest
    else newBatch j :: b :: rest

def schedule (s : ℕ) (js : List ℤ) : List Batch := js.foldl (fun b j => scheduleStep s j b) []

def ScheduleValid (s q : ℕ) (l : List Batch) : Prop :=
  l.Pairwise (fun a b => b.key < a.key) ∧
    (∀ b ∈ l, 1 ≤ b.number ∧ b.number ≤ q ∧ 0 < b.used ∧ b.used ≤ b.capacity s) ∧
    ∀ b ∈ l, b.number ≠ 1 → ∃ c ∈ l,
      c.level = b.level ∧ c.number + 1 = b.number ∧ c.used = c.capacity s

theorem scheduleStep_used (s : ℕ) (j : ℤ) (l : List Batch) :
    ((scheduleStep s j l).map Batch.used).sum = (l.map Batch.used).sum + 1 := by
  cases l with
  | nil => rfl
  | cons b r =>
    simp only [scheduleStep]
    split
    · split
      · simp only [List.map_cons, List.sum_cons]; omega
      · simp only [List.map_cons, List.sum_cons]; omega
    · simp only [newBatch, List.map_cons, List.sum_cons]; omega

theorem scheduleStep_levels {j k : ℤ} {s : ℕ} {l : List Batch}
    (hj : j ≤ k) (hl : ∀ b ∈ l, b.level ≤ k) :
    ∀ b ∈ scheduleStep s j l, b.level ≤ k := by
  cases l with
  | nil =>
    intro b hb
    rw [List.mem_singleton.mp hb]
    exact hj
  | cons b r =>
    rw [scheduleStep]
    split
    · rename_i h
      split
      · intro a ha
        rcases List.mem_cons.mp ha with rfl | ha
        · exact h.le.trans hj
        · exact hl a (List.mem_cons_of_mem _ ha)
      · intro a ha
        rcases List.mem_cons.mp ha with rfl | ha
        · exact hj
        · exact hl a ha
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact hj
      · exact hl a ha

theorem scheduleStep_valid {s q n : ℕ} {l : List Batch}
    (hs : 0 < s) (hq : 0 < q) (hcap : n ≤ s ^ q)
    {j : ℤ} (hj : ∀ b ∈ l, b.level ≤ j)
    (hl : ScheduleValid s q l) (hN : (l.map Batch.used).sum < n) :
    ScheduleValid s q (scheduleStep s j l) := by
  obtain ⟨hsort, hsize, hprev⟩ := hl
  have hnew : 1 ≤ (newBatch j).number ∧ (newBatch j).number ≤ q ∧ 0 < (newBatch j).used ∧
      (newBatch j).used ≤ (newBatch j).capacity s := by
    simp only [newBatch, Batch.capacity, pow_one]
    omega
  cases l with
  | nil =>
    refine ⟨by simp [scheduleStep], ?_, ?_⟩
    · intro b hb
      rw [List.mem_singleton.mp hb]
      exact hnew
    · intro b hb
      rw [List.mem_singleton.mp hb]
      exact fun he => (he rfl).elim
  | cons b r =>
    have hb := hsize b List.mem_cons_self
    obtain ⟨hbr, hr⟩ := List.pairwise_cons.mp hsort
    have hble (w : Batch) (hw : w ∈ b :: r) : w.level ≤ b.level := by
      rcases List.mem_cons.mp hw with rfl | hw
      · exact le_rfl
      · rcases batch_key_lt.mp (hbr w hw) with h | h
        · exact h.le
        · exact h.1.le
    rw [scheduleStep]
    split
    · rename_i he
      split
      · rename_i hu
        let b' := {b with used := b.used + 1}
        have hkey : b'.key = b.key := rfl
        refine ⟨List.pairwise_cons.mpr ⟨(show ∀ w ∈ r, w.key < b'.key from by rw [hkey]; exact hbr), hr⟩, ?_, ?_⟩
        · intro w hw
          rcases List.mem_cons.mp hw with rfl | hw
          · exact ⟨hb.1, hb.2.1, by simp, Nat.succ_le_of_lt hu⟩
          · exact hsize w (List.mem_cons_of_mem _ hw)
        · intro w hw hnot
          obtain ⟨v,hv,hl,hk,hf⟩ := hprev (if w = b' then b else w) (by
            split
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ ((List.mem_cons.mp hw).resolve_left ‹w ≠ b'›))
            (by by_cases h : w = b' <;> simpa [h,b'] using hnot)
          have hwb : w.level = (if w = b' then b else w).level ∧
              w.number = (if w = b' then b else w).number := by
            by_cases h : w = b' <;> simp [h,b']
          rw [← hwb.1] at hl
          rw [← hwb.2] at hk
          have hv' : v ∈ r := by
            rcases List.mem_cons.mp hv with hv | hv
            · rw [hv] at hk hl
              rcases List.mem_cons.mp hw with hw | hw
              · rw [hw] at hk
                dsimp at hk
                omega
              · rcases batch_key_lt.mp (hbr _ hw) with h | h <;> omega
            · exact hv
          exact ⟨v, List.mem_cons_of_mem _ hv', hl,hk,hf⟩
      · rename_i hu
        let b' : Batch := ⟨j,b.number+1,1⟩
        have hbfull : b.used = b.capacity s := le_antisymm hb.2.2.2 (le_of_not_gt hu)
        have hbq : b.number < q := by
          by_contra! h
          have hh : b.number = q := by omega
          have hn : b.used ≥ n := by simpa [hbfull, Batch.capacity, hh] using hcap
          simp only [List.map_cons, List.sum_cons] at hN
          omega
        have hkb : b.key < b'.key := batch_key_lt.mpr (Or.inr ⟨he, Nat.lt_succ_self _⟩)
        refine ⟨List.pairwise_cons.mpr ⟨?_, hsort⟩, ?_, ?_⟩
        · intro w hw
          rcases List.mem_cons.mp hw with rfl | hw
          · exact hkb
          · exact (hbr w hw).trans hkb
        · intro w hw
          rcases List.mem_cons.mp hw with rfl | hw
          · exact ⟨by dsimp [b']; omega, by dsimp [b']; omega, by simp, Nat.pow_pos hs⟩
          · exact hsize w hw
        · intro w hw hnot
          rcases List.mem_cons.mp hw with rfl | hw
          · exact ⟨b, List.mem_cons_of_mem _ List.mem_cons_self, he, rfl, hbfull⟩
          · obtain ⟨c,hc,he,hk,hf⟩ := hprev w hw hnot
            exact ⟨c,List.mem_cons_of_mem _ hc,he,hk,hf⟩
    · rename_i he
      have hlt : b.level < j := lt_of_le_of_ne (hj b List.mem_cons_self) he
      refine ⟨List.pairwise_cons.mpr ⟨fun w hw => batch_key_lt.mpr (Or.inl ((hble w hw).trans_lt hlt)), hsort⟩, ?_, ?_⟩
      · intro w hw
        rcases List.mem_cons.mp hw with rfl | hw
        · exact hnew
        · exact hsize w hw
      · intro w hw hnot
        rcases List.mem_cons.mp hw with rfl | hw
        · exact (hnot rfl).elim
        · obtain ⟨c,hc,he,hk,hf⟩ := hprev w hw hnot
          exact ⟨c,List.mem_cons_of_mem _ hc,he,hk,hf⟩

theorem schedule_used (s : ℕ) (js : List ℤ) :
    ((schedule s js).map Batch.used).sum = js.length := by
  induction js using List.reverseRecOn with
  | nil => rfl
  | append_singleton js j ih =>
    simp only [schedule, List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_append, List.length_singleton]
    rw [scheduleStep_used]
    exact congrArg (· + 1) ih

theorem schedule_levels (s : ℕ) {js : List ℤ} {j : ℤ} (hs : ∀ i ∈ js, i ≤ j) :
    ∀ b ∈ schedule s js, b.level ≤ j := by
  induction js using List.reverseRecOn generalizing j with
  | nil => simp [schedule]
  | append_singleton js i ih =>
    simp only [schedule, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact scheduleStep_levels (hs i (List.mem_append_right _ List.mem_cons_self))
      (ih (fun u hu => hs u (List.mem_append_left _ hu)))

theorem schedule_valid {s q n : ℕ} (hs : 0 < s) (hq : 0 < q) (hcap : n ≤ s ^ q)
    (js : List ℤ) (hn : js.length ≤ n) (hord : js.Pairwise (· ≤ ·)) :
    ScheduleValid s q (schedule s js) := by
  induction js using List.reverseRecOn with
  | nil => simp [ScheduleValid, schedule]
  | append_singleton js j ih =>
    have h := List.pairwise_append.mp hord
    have hlen : js.length < n := by simp at hn; omega
    have hc : schedule s (js ++ [j]) = scheduleStep s j (schedule s js) := by
      simp [schedule, List.foldl_append]
    rw [hc]
    exact scheduleStep_valid hs hq hcap
      (schedule_levels s (fun i hi => h.2.2 i hi j List.mem_cons_self))
      (ih hlen.le h.1) (by rw [schedule_used]; exact hlen)

end DeterministicInsertion.Extension
