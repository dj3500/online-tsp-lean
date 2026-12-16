module

public import DeterministicInsertion.Extensions.ArrayStream

/-! Stream invariants and the proof that a new request never moves an old one. -/

@[expose] public section

open Finset
open scoped BigOperators Classical

namespace DeterministicInsertion.Extension

noncomputable def batchCharge (g : ℕ) (b : Batch) : ℝ :=
  (3 / 2) * batchConstant g * scale b.level

noncomputable def chargeSum (g : ℕ) (l : List Batch) : ℝ := (l.map (batchCharge g)).sum

theorem batchConstant_nonneg (g : ℕ) : 0 ≤ batchConstant g := by
  unfold batchConstant overflowConstant disorderConstant badConstant exceptionalConstant
  positivity [chartConstant_pos 0, ε_pos, scale_pos (g : ℤ)]

variable {α : Type*} [MetricSpace α] [DecidableEq α]

omit [MetricSpace α] [DecidableEq α] in
private theorem batch_nonempty_of_used {xs : List α} {b : Batch}
    (hused : 0 < b.used) (hlen : b.used ≤ xs.length) : suffixSites xs b.used ≠ [] := by
  intro h
  have hl := suffixSites_length xs b.used
  rw [h, List.length_nil, min_eq_left hlen] at hl
  omega

structure RebuildValid (g s : ℕ) (xs : List α) (b : Batch) : Prop where
  ordered : (rebuildBatch g s xs b).Ordered
  fits : (rebuildBatch g s xs b).Fits (reservation g s b)
  perm : (rebuildBatch g s xs b).word.Perm (suffix xs b.used)
  cost : ∀ l : Layout α, (∀ a ∈ l.word, a ∈ xs) →
    linearLength ((l ++ rebuildBatch g s xs b).word) ≤ linearLength l.word + batchCharge g b

theorem rebuild_valid (g s : ℕ) (hg : 0 < g) {xs : List α} {b : Batch}
    (hused : 0 < b.used) (hcap : b.used ≤ b.capacity s) (hlen : b.used ≤ xs.length)
    (hband : guideBand xs = some b.level) : RebuildValid g s xs b := by
  have hne : xs ≠ [] := by intro h; rw [h] at hlen; simp at hlen; omega
  let P := snapshot xs hne
  let r := suffixSites xs b.used
  let N := b.capacity s
  have hN : 0 < N := hused.trans_le hcap
  have hl : r.length ≤ N := by rw [suffixSites_length, min_eq_left hlen]; exact hcap
  have hr : r ≠ [] := batch_nonempty_of_used hused hlen
  have hlo : scale b.level ≤ P.offline.length := by rw [P.offline_length]; exact (scaleBand_spec hband).1
  have hhi : P.offline.length < scale (b.level+1) := by rw [P.offline_length]; exact (scaleBand_spec hband).2
  let a := P.occupied g N b.level r
  have he : rebuildBatch g s xs b = a := dite_eq_left hne
  have hp : a.word.Perm (suffix xs b.used) := by
    rw [P.occupied_word, ← suffixSites_values]
    exact P.batchRead_perm g N b.level r hr hhi
  refine ⟨he ▸ P.occupied_ordered g N b.level r,
    he ▸ P.occupied_fits hg hN b.level r hl hlo hhi, he ▸ hp, ?_⟩
  intro l hs
  rw [he, Layout.word_append]
  have ht : batchConstant g * P.offline.length ≤ batchCharge g b := by
    rw [batchCharge, mul_comm (3 / 2), mul_assoc]
    exact mul_le_mul_of_nonneg_left (hhi.le.trans_eq (scale_succ _)) (batchConstant_nonneg g)
  have hc : linearLength a.word ≤ batchCharge g b := by
    have h := P.batchRead_bound hg hN b.level r hr hl hlo hhi
      (incoming := 0) (by linarith [P.offline.length_nonneg])
    rw [← P.occupied_word, zero_add] at h
    exact h.trans ht
  cases he' : l.word with
  | nil => simpa [linearLength] using hc
  | cons p tail =>
    cases ha : a.word with
    | nil =>
      have hnon : 0 ≤ batchCharge g b := by
        unfold batchCharge
        positivity [batchConstant_nonneg g, scale_pos b.level]
      simp only [List.append_nil]
      exact le_add_of_nonneg_right hnon
    | cons x r' =>
      have hlast : tail.getLastD p ∈ xs := hs _ (he'.symm ▸ List.getLastD_mem_cons)
      have hx : x ∈ xs := (List.drop_sublist ..).subset (hp.mem_iff.mp (ha.symm ▸ List.mem_cons_self))
      have hd : dist (tail.getLastD p) x ≤ P.offline.length / 2 := by
        have h := P.diameter (P.site ⟨_,hlast⟩) (P.site ⟨x,hx⟩)
        rwa [P.site_point,P.site_point] at h
      have h := P.batchRead_bound hg hN b.level r hr hl hlo hhi hd
      rw [← P.occupied_word, ha] at h
      simp only [List.cons_append, linearLength, pathFrom_append_last, pathFrom]
      exact add_le_add (le_refl _) (h.trans ht)

theorem rebuild_grow (g s : ℕ) {xs : List α} (x : α) (b : Batch) (hm : b.used ≤ xs.length)
    (hhi : guideLength (xs ++ [x]) < scale (b.level+1)) :
    rebuildBatch g s xs b ⊆ rebuildBatch g s (xs ++ [x]) {b with used := b.used + 1} := by
  by_cases h : xs = []
  · simp [rebuildBatch,h]
  have hn : xs ++ [x] ≠ [] := by simp
  rw [rebuildBatch, dite_eq_left h, rebuildBatch, dite_eq_left hn]
  apply (snapshot xs h).occupied_extend (snapshot (xs ++ [x]) hn) (List.prefix_append _ _)
  · exact suffixSites_grow xs b.used x hm
  · rwa [Snapshot.offline_length]

namespace StreamState

structure Valid (g s q : ℕ) (xs : List α) (a : StreamState α) : Prop where
  schedule : ScheduleValid s q a.batches
  size : a.initial + (a.batches.map Batch.used).sum = xs.length
  level : guideBand xs = a.batches.head?.map Batch.level
  sealedOrder : a.sealed.Ordered
  sealedFits : a.sealed.Fits (a.baseAddress g s)
  sealedPerm : a.sealed.word.Perm (xs.take (xs.length - a.used))
  sealedCost : linearLength a.sealed.word ≤ chargeSum g a.batches.tail
  activeRule : a.active = (a.batches.head?.map (rebuildBatch g s xs)).getD []

variable {g s q : ℕ} {xs : List α} {a : StreamState α}

theorem Valid.used_le (h : Valid g s q xs a) : a.used ≤ xs.length := by
  have he := h.size
  cases hb : a.batches with
  | nil => simp [used,hb]
  | cons b r =>
    simp only [hb,List.map_cons,List.sum_cons] at he
    change (a.batches.head?.map Batch.used).getD 0 ≤ _
    rw [hb]
    change b.used ≤ _
    omega

theorem Valid.batchFacts (h : Valid g s q xs a) (hg : 0 < g) {b : Batch} (hb : a.batches.head? = some b) :
    RebuildValid g s xs b := by
  have hm : b ∈ a.batches := by
    obtain ⟨r, hr⟩ := List.head?_eq_some_iff.mp hb
    rw [hr]
    exact List.mem_cons_self
  have hs := (h.schedule.2.1 b hm).2.2
  have hused := h.used_le
  rw [used,hb,Option.map_some,Option.getD_some] at hused
  apply rebuild_valid g s hg hs.1 hs.2 hused
  simpa only [hb, Option.map_some] using h.level

theorem Valid.word_perm (h : Valid g s q xs a) (hg : 0 < g) : (a.layout g s).word.Perm xs := by
  have hp := h.sealedPerm
  have hr := h.activeRule
  cases hb : a.batches with
  | nil =>
    have he : a.active = [] := by simpa [hb] using hr
    have hu : a.used = 0 := by simp [used,hb]
    simpa [layout,he,Layout.word,Layout.shift,hu] using hp
  | cons b r =>
    have he : a.active = rebuildBatch g s xs b := by simpa [hb] using hr
    have hu : a.used = b.used := by rw [used,hb]; rfl
    rw [hu] at hp
    have hf := h.batchFacts hg (b := b) (by rw [hb]; rfl)
    rw [layout,Layout.word_append,Layout.word_shift,he]
    exact (hp.append hf.perm).trans (List.Perm.of_eq (List.take_append_drop ..))

theorem Valid.ordered_fits (h : Valid g s q xs a) (hg : 0 < g) :
    (a.layout g s).Ordered ∧ (a.layout g s).Fits (a.reserved g s) := by
  have hr := h.activeRule
  cases hb : a.batches with
  | nil =>
    have he : a.active = [] := by simpa [hb] using hr
    have hh : a.baseAddress g s = a.reserved g s := by simp [baseAddress,reserved,hb]
    simpa [layout,he,Layout.shift,hh] using And.intro h.sealedOrder h.sealedFits
  | cons b r =>
    have he : a.active = rebuildBatch g s xs b := by simpa [hb] using hr
    have hf := h.batchFacts hg (b := b) (by rw [hb]; rfl)
    have hh : a.baseAddress g s + reservation g s b = a.reserved g s := by
      simp only [baseAddress,reserved,hb,List.tail_cons,List.map_cons,List.sum_cons]
      omega
    rw [layout,he]
    exact ⟨Layout.ordered_join h.sealedOrder h.sealedFits hf.ordered,
      hh ▸ Layout.fits_join h.sealedFits hf.fits⟩

theorem Valid.cost (h : Valid g s q xs a) (hg : 0 < g) :
    linearLength (a.layout g s).word ≤ chargeSum g a.batches := by
  have hr := h.activeRule
  have hc := h.sealedCost
  cases hb : a.batches with
  | nil =>
    have he : a.active = [] := by simpa [hb] using hr
    simpa [layout,Layout.shift,he,hb] using hc
  | cons b r =>
    have he : a.active = rebuildBatch g s xs b := by simpa [hb] using hr
    have hf := h.batchFacts hg (b := b) (by rw [hb]; rfl)
    rw [layout,Layout.word_append,Layout.word_shift,he]
    have hseen : ∀ x ∈ a.sealed.word, x ∈ xs :=
      fun x hx => (List.take_sublist ..).subset (h.sealedPerm.mem_iff.mp hx)
    rw [hb] at hc
    have h1 := hf.cost a.sealed hseen
    simp only [Layout.word_append] at h1
    unfold chargeSum at hc ⊢
    simp only [List.tail_cons,List.map_cons,List.sum_cons] at hc ⊢
    linarith

theorem Valid.previous_le (h : Valid g s q xs a) (x : α) {j : ℤ}
    (hj : guideBand (xs ++ [x]) = some j) : ∀ b ∈ a.batches, b.level ≤ j := by
  intro b hb
  cases he : a.batches with
  | nil => simp [he] at hb
  | cons c r =>
    have hc : guideBand xs = some c.level := by rw [h.level,he]; rfl
    have hle := scaleBand_mono (onlineGuideLength_mono (List.prefix_append xs [x])) hc hj
    rcases List.mem_cons.mp (he ▸ hb) with rfl | hb
    · exact hle
    · have hsort := h.schedule.1
      rw [he] at hsort
      rcases batch_key_lt.mp ((List.pairwise_cons.mp hsort).1 _ hb) with h | h
      · exact h.le.trans hle
      · exact h.1.le.trans hle

private theorem zero_length_of_band {ys : List α} (h : guideBand ys = none)
    {l : List α} (hmem : ∀ x ∈ l, x ∈ ys) : linearLength l = 0 := by
  have hz : guideLength ys ≤ 0 := scaleBand_none.mp h
  have hdist (x y : α) (hx : x ∈ ys) (hy : y ∈ ys) : dist x y = 0 := by
    have hp := onlineTour_perm ys
    exact le_antisymm ((distance_le_linearLength (hp.mem_iff.mpr hx) (hp.mem_iff.mpr hy)).trans
      ((linearLength_le_cycle _).trans hz)) dist_nonneg
  induction l with
  | nil => rfl
  | cons p l ih =>
    cases l with
    | nil => rfl
    | cons q r =>
      have he := hdist p q (hmem _ List.mem_cons_self) (hmem _ (by simp))
      have ht := ih (fun _ hx => hmem _ (List.mem_cons_of_mem _ hx))
      change dist p q + linearLength (q :: r) = 0
      simp [he,ht]

theorem Valid.step_zero (h : Valid g s q xs a) (x : α) (hj : guideBand (xs ++ [x]) = none) :
    Valid g s q (xs ++ [x]) (a.zeroStep x) := by
  have hzero : guideBand xs = none := scaleBand_none.mpr
    ((onlineGuideLength_mono (List.prefix_append xs [x])).trans (scaleBand_none.mp hj))
  have hb : a.batches = [] := by
    cases he : a.batches with
    | nil => rfl
    | cons b r =>
      have hh := h.level
      rw [hzero,he] at hh
      simp at hh
  have he : a.initial = xs.length := by simpa [hb] using h.size
  have hf : a.sealed.Fits a.initial := by simpa [baseAddress,hb] using h.sealedFits
  have hp : a.sealed.word.Perm xs := by simpa [used,hb] using h.sealedPerm
  have hs : (a.sealed ++ [(a.initial,x)]).word.Perm (xs ++ [x]) := by
    rw [Layout.word_append]
    exact hp.append (List.Perm.refl _)
  refine ⟨by simp [zeroStep,ScheduleValid], by simp [zeroStep,he],hj, ?_, ?_, ?_, ?_,rfl⟩
  · exact List.pairwise_append.mpr ⟨h.sealedOrder,by simp,fun p hp q hq => by
      obtain rfl := List.mem_singleton.mp hq
      exact hf p hp⟩
  · change (a.sealed ++ [(a.initial,x)]).Fits (a.initial + 1 + 0)
    apply Layout.fits_join (r := [(0,x)]) hf
    intro p hp
    rw [List.mem_singleton.mp hp]
    exact Nat.one_pos
  · have hh : (xs ++ [x]).take ((xs ++ [x]).length - (a.zeroStep x).used) = xs ++ [x] := by
      change (xs ++ [x]).take ((xs ++ [x]).length - 0) = _
      simp
    rw [hh]
    exact hs
  · have hh := zero_length_of_band hj (fun p hp => hs.mem_iff.mp hp)
    simpa only [zeroStep,hh,chargeSum,List.tail_nil,List.map_nil,List.sum_nil] using (le_refl (0 : ℝ))

theorem Valid.step_launch (h : Valid g s q xs a) (hg : 0 < g) (x : α) (b : Batch) (hu : b.used = 1)
    (hj : guideBand (xs ++ [x]) = some b.level)
    (hs : ScheduleValid s q (b :: a.batches)) :
    Valid g s q (xs ++ [x]) (a.launch g s b (rebuildBatch g s (xs ++ [x]) b)) := by
  refine ⟨hs, ?_,hj,(h.ordered_fits hg).1,(h.ordered_fits hg).2, ?_,h.cost hg,rfl⟩
  · simp only [launch,List.length_append,List.length_singleton,List.map_cons,List.sum_cons,hu]
    have he := h.size
    omega
  · have he : (xs ++ [x]).length - (a.launch g s b (rebuildBatch g s (xs ++ [x]) b)).used = xs.length := by
      simp [launch,used,hu]
    rw [he,List.take_append_of_le_length le_rfl,List.take_length]
    exact h.word_perm hg

theorem Valid.step_continue (h : Valid g s q xs a) (x : α) (b : Batch) (r : List Batch)
    (ha : a.batches = b :: r) (hj : guideBand (xs ++ [x]) = some b.level)
    (hs : ScheduleValid s q ({b with used := b.used + 1} :: r)) :
    Valid g s q (xs ++ [x]) (a.grow {b with used := b.used + 1} r
      (rebuildBatch g s (xs ++ [x]) {b with used := b.used + 1})) := by
  have hu : a.used = b.used := by rw [used,ha]; rfl
  have hprefix : (xs ++ [x]).take ((xs ++ [x]).length - (b.used + 1)) = xs.take (xs.length - b.used) := by
    rw [List.length_append,List.length_singleton,show xs.length+1-(b.used+1)=xs.length-b.used by omega,
      List.take_append_of_le_length (Nat.sub_le ..)]
  refine ⟨hs, ?_,hj,h.sealedOrder, ?_, ?_, ?_,rfl⟩
  · have he := h.size
    simp only [ha,List.map_cons,List.sum_cons] at he
    simp only [grow,List.length_append,List.length_singleton,List.map_cons,List.sum_cons]
    omega
  · simpa [grow,baseAddress,ha] using h.sealedFits
  · change a.sealed.word.Perm ((xs ++ [x]).take ((xs ++ [x]).length - (b.used+1)))
    rw [hprefix, ← hu]
    exact h.sealedPerm
  · simpa [grow,ha] using h.sealedCost

end StreamState

theorem arrayState_valid {q n : ℕ} (hq : 0 < q) (hn : 0 < n) {xs : List α} (hlen : xs.length ≤ n) :
    StreamState.Valid (7*q) (epochGrowth n q) q xs (arrayState q n xs) := by
  let s := epochGrowth n q
  let g := 7*q
  obtain ⟨hs,hcap,_⟩ := epochGrowth_bounds hn hq
  have hg : 0 < g := Nat.mul_pos (by decide) hq
  induction xs using List.reverseRecOn with
  | nil =>
    rw [arrayState,List.reverseRecOn_nil]
    change StreamState.Valid g s q ([] : List α) StreamState.empty
    refine ⟨by simp [StreamState.empty,ScheduleValid],rfl, ?_,List.Pairwise.nil,
      by simp [StreamState.empty,Layout.Fits],List.Perm.nil,le_rfl,rfl⟩
    exact scaleBand_none.mpr le_rfl
  | append_singleton ys x ih =>
    have hlen' : ys.length < n := by simp only [List.length_append,List.length_singleton] at hlen; omega
    have h := ih hlen'.le
    let a := arrayState q n ys
    let read := rebuildBatch g s (ys ++ [x])
    change StreamState.Valid g s q ys a at h
    rw [arrayState_snoc]
    change StreamState.Valid g s q (ys ++ [x]) (a.step g s read x (guideBand (ys ++ [x])))
    cases hj : guideBand (ys ++ [x]) with
    | none => exact h.step_zero x hj
    | some j =>
      have hN : (a.batches.map Batch.used).sum < n := by
        have hs := h.size
        change a.initial + (a.batches.map Batch.used).sum = ys.length at hs
        omega
      have hv : ScheduleValid s q (scheduleStep s j a.batches) :=
        scheduleStep_valid hs hq hcap (h.previous_le x hj) h.schedule hN
      rw [StreamState.step_some]
      cases hb : a.batches with
      | nil =>
        rw [hb] at hv
        change ScheduleValid s q [newBatch j] at hv
        exact h.step_launch hg x (newBatch j) rfl hj (by simpa only [hb] using hv)
      | cons b r =>
        rw [hb,scheduleStep] at hv
        change StreamState.Valid g s q (ys ++ [x])
          (if b.level = j then
            if b.used < b.capacity s then a.grow {b with used := b.used + 1} r (read {b with used := b.used + 1})
            else a.launch g s ⟨j,b.number+1,1⟩ (read ⟨j,b.number+1,1⟩)
          else a.launch g s (newBatch j) (read (newBatch j)))
        by_cases he : b.level = j
        · rw [ite_eq_left he] at hv ⊢
          by_cases hu : b.used < b.capacity s
          · rw [ite_eq_left hu] at hv ⊢
            exact h.step_continue x b r hb (he.symm ▸ hj) hv
          · rw [ite_eq_right hu] at hv ⊢
            exact h.step_launch hg x ⟨j,b.number+1,1⟩ rfl hj (by simpa only [hb] using hv)
        · rw [ite_eq_right he] at hv ⊢
          exact h.step_launch hg x (newBatch j) rfl hj (by simpa only [hb] using hv)

end DeterministicInsertion.Extension
