module

public import DeterministicInsertion.Extensions.ArrayStreamProof

/-! The array algorithm with a known horizon: every old cell is immutable,
and every prefix meets both the space and the path bound. -/

@[expose] public section

open Finset
open scoped BigOperators Classical

namespace DeterministicInsertion.Extension

variable {α : Type*} [MetricSpace α] [DecidableEq α]

namespace StreamState

theorem Valid.extend_layout {g s q : ℕ} {xs : List α} {a : StreamState α}
    (h : Valid g s q xs a) (x : α) :
    a.layout g s ⊆ (a.step g s (rebuildBatch g s (xs ++ [x])) x
      (guideBand (xs ++ [x]))).layout g s := by
  let j := guideBand (xs ++ [x])
  cases he : j with
  | none =>
    have hzero : guideBand xs = none := scaleBand_none.mpr
      ((onlineGuideLength_mono (List.prefix_append xs [x])).trans (scaleBand_none.mp he))
    have hb : a.batches = [] := by
      cases hb : a.batches with
      | nil => rfl
      | cons b r =>
        have hh := h.level
        rw [hzero,hb] at hh
        change none = some b.level at hh
        cases hh
    have ha : a.active = [] := by simpa [hb] using h.activeRule
    change a.layout g s ⊆ (a.step g s _ x j).layout g s
    rw [he,step]
    simp [layout,Layout.shift,stepWith,zeroStep,ha]
  | some k =>
    change a.layout g s ⊆ (a.step g s _ x j).layout g s
    rw [he,step_some]
    have hlaunch (b : Batch) (l : Layout α) : a.layout g s ⊆ (a.launch g s b l).layout g s :=
      List.subset_append_left ..
    cases hb : a.batches with
    | nil => exact hlaunch _ _
    | cons b r =>
      simp only
      by_cases hk : b.level = k
      · rw [ite_eq_left hk]
        by_cases hfull : b.used < b.capacity s
        · rw [ite_eq_left hfull]
          have ha : a.active = rebuildBatch g s xs b := by simpa [hb] using h.activeRule
          have hu := h.used_le
          rw [used,hb] at hu
          change b.used ≤ xs.length at hu
          have hi := (scaleBand_spec he).2
          rw [← hk] at hi
          have hgr := rebuild_grow g s x b hu hi
          have hbase : (a.grow {b with used := b.used + 1} r
              (rebuildBatch g s (xs ++ [x]) {b with used := b.used + 1})).baseAddress g s =
              a.baseAddress g s := by simp [baseAddress,grow,hb]
          intro p hp
          change p ∈ a.sealed ++ a.active.shift (a.baseAddress g s) at hp
          change p ∈ a.sealed ++ (rebuildBatch g s (xs ++ [x])
            {b with used := b.used+1}).shift _
          rw [hbase]
          rcases List.mem_append.mp hp with hp | hp
          · exact List.mem_append_left _ hp
          · rw [ha] at hp
            exact List.mem_append_right _ (Layout.extend_shift hgr _ hp)
        · rw [ite_eq_right hfull]
          exact hlaunch _ _
      · rw [ite_eq_right hk]
        exact hlaunch _ _

end StreamState

theorem arrayState_extension {q n : ℕ} (hq : 0 < q) (hn : 0 < n) {xs : List α}
    (hlen : xs.length ≤ n) (x : α) :
    (arrayState q n xs).layout (7*q) (epochGrowth n q) ⊆
      (arrayState q n (xs ++ [x])).layout (7*q) (epochGrowth n q) := by
  rw [arrayState_snoc]
  exact (arrayState_valid hq hn hlen).extend_layout x

theorem arrayState_space (q n : ℕ) (hq : 0 < q) (hn : 0 < n) {δ : ℝ} (hδ : 3 / (q : ℝ) ≤ δ)
    (hcut : arrayCutoff q ≤ n) {xs : List α} (hlen : xs.length ≤ n) :
    (arrayState q n xs).reserved (7*q) (epochGrowth n q) ≤ ⌊(n : ℝ) ^ (1+δ)⌋₊ := by
  let a := arrayState q n xs
  let s := epochGrowth n q
  have h := arrayState_valid hq hn hlen
  have he := h.size
  have ⟨hnd,hkey⟩ := schedule_nodup_keys h.schedule
  have hused (b : Batch) (hb : b ∈ a.batches.toFinset) :=
    h.schedule.2.1 b (List.mem_toFinset.mp hb)
  obtain ⟨hs,_,_⟩ := epochGrowth_bounds hn hq
  have htotal : ∑ b ∈ a.batches.toFinset, b.used ≤ n := by
    rw [List.sum_toFinset _ hnd]
    change a.initial + (a.batches.map Batch.used).sum = xs.length at he
    change (a.batches.map Batch.used).sum ≤ n
    omega
  have hprev (b : Batch) (hb : b ∈ a.batches.toFinset) (hno : b.number ≠ 1) :
      1 < b.number ∧ ∃ c ∈ a.batches.toFinset,
        c.level = b.level ∧ c.number+1 = b.number ∧ c.used = c.capacity s := by
    obtain ⟨c,hc,h₀,h₁,h₂⟩ := h.schedule.2.2 b (List.mem_toFinset.mp hb) hno
    have hb' := (hused b hb).1
    exact ⟨by omega,c,List.mem_toFinset.mpr hc,h₀,h₁,h₂⟩
  have hD (b : Batch) (_hb : b ∈ a.batches.toFinset) :
      0 < batchDepth (7*q) (b.capacity s) ∧
        scale (↑(7*q : ℕ) : ℤ) ^ (batchDepth (7*q) (b.capacity s)-1) ≤ b.capacity s := by
    obtain ⟨h₀,_,h₁⟩ := batchDepth_spec (show 0 < 7*q by omega) (N := b.capacity s) (Nat.pow_pos hs)
    exact ⟨h₀,h₁⟩
  have hi : a.initial ≤ n := by
    change a.initial + (a.batches.map Batch.used).sum = xs.length at he
    omega
  have hh := scheduled_reservations_fit n q hn hq hδ hcut a.batches.toFinset
    (fun b hb => (hused b hb).2.2.1) htotal hkey (fun b hb => (hused b hb).2.1)
    hprev (fun b => batchDepth (7*q) (b.capacity s)) hD a.initial hi
  change a.initial + (a.batches.map (reservation (7*q) s)).sum ≤ _
  rw [← List.sum_toFinset _ hnd]
  exact hh

noncomputable def arrayRatio (q : ℕ) : ℝ :=
  max (arrayCutoff q : ℝ) (9 * q * batchConstant (7*q) * competitiveConstant)

theorem arrayRatio_pos (q : ℕ) : 0 < arrayRatio q := by
  apply lt_of_lt_of_le _ (le_max_left ..)
  have h : 0 < arrayCutoff q := Nat.pow_pos (by omega)
  exact_mod_cast h

theorem arrayState_competitive {q n : ℕ} (hq : 0 < q) (hn : 0 < n) {xs t : List α}
    (hlen : xs.length ≤ n) (ht : t.Perm xs) :
    linearLength ((arrayState q n xs).layout (7*q) (epochGrowth n q)).word ≤
      (9 * q * batchConstant (7*q) * competitiveConstant) * linearLength t := by
  let a := arrayState q n xs
  let g := 7*q
  let s := epochGrowth n q
  have h := arrayState_valid hq hn hlen
  have hc := h.cost (show 0 < g by dsimp [g]; omega)
  have ⟨hnd,hkey⟩ := schedule_nodup_keys h.schedule
  cases hb : a.batches with
  | nil =>
    have he : a.batches = [] := hb
    change linearLength (a.layout g s).word ≤ chargeSum g a.batches at hc
    rw [he] at hc
    refine hc.trans ?_
    change 0 ≤ _
    positivity [batchConstant_nonneg (7*q),competitiveConstant_pos,linearLength_nonneg t]
  | cons b r =>
    have he : guideBand xs = some b.level := by rw [h.level,hb]; rfl
    have hJ (d : Batch) (hd : d ∈ a.batches.toFinset) : d.level ≤ b.level := by
      have h' := List.mem_toFinset.mp hd
      rw [hb] at h'
      rcases List.mem_cons.mp h' with rfl | hr
      · exact le_rfl
      · have ho := h.schedule.1
        rw [hb] at ho
        rcases batch_key_lt.mp ((List.pairwise_cons.mp ho).1 _ hr) with h | h
        · exact h.le
        · exact h.1.le
    change linearLength (a.layout g s).word ≤ chargeSum g a.batches at hc
    unfold chargeSum at hc
    rw [← List.sum_toFinset _ hnd] at hc
    exact hc.trans (scheduled_path_estimate a.batches.toFinset (batchCharge g) hJ
      (fun p hp => let h := h.schedule.2.1 p (List.mem_toFinset.mp hp); ⟨h.1,h.2.1⟩)
      hkey (fun _ _ => le_rfl) ht (scaleBand_spec he).1)

def arrivalLayout (xs : List α) : Layout α := xs.zipIdx.map Prod.swap

omit [MetricSpace α] [DecidableEq α] in
@[simp] theorem arrivalLayout_word (xs : List α) : (arrivalLayout xs).word = xs := by
  rw [Layout.word,arrivalLayout,List.map_map]
  exact List.zipIdx_map_fst 0 xs

omit [MetricSpace α] [DecidableEq α] in
theorem arrivalLayout_ordered (xs : List α) : (arrivalLayout xs).Ordered := by
  have he : (arrivalLayout xs).map Prod.fst = List.range xs.length := by
    rw [arrivalLayout,List.map_map]
    change (xs.zipIdx 0).map Prod.snd = _
    rw [List.zipIdx_map_snd,List.range_eq_range']
  exact List.pairwise_map.mp (he.symm ▸ List.pairwise_lt_range)

omit [MetricSpace α] [DecidableEq α] in
theorem arrivalLayout_fits (xs : List α) : (arrivalLayout xs).Fits xs.length := by
  intro a ha
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ha
  have ht := List.mem_zipIdx (x := p.1) (i := p.2) (by cases p; exact hp)
  simpa only [Prod.swap,zero_add] using ht.2.1

noncomputable def arrayLayout (q n : ℕ) (xs : List α) : Layout α :=
  if n < arrayCutoff q then arrivalLayout xs
  else (arrayState q n xs).layout (7*q) (epochGrowth n q)

theorem arrayLayout_legal (q n : ℕ) (hq : 0 < q) (hn : 0 < n) (xs : List α) (x : α)
    (hlen : xs.length < n) :
    arrayLayout q n xs ⊆ arrayLayout q n (xs ++ [x]) := by
  unfold arrayLayout
  by_cases hcut : n < arrayCutoff q
  · rw [ite_eq_left hcut,ite_eq_left hcut,arrivalLayout,arrivalLayout,List.zipIdx_append,List.map_append]
    exact List.subset_append_left ..
  · rw [ite_eq_right hcut,ite_eq_right hcut]
    exact arrayState_extension hq hn hlen.le x

theorem arrayLayout_valid (q n : ℕ) (hq : 0 < q) (hn : 0 < n) {δ : ℝ}
    (hδ : 3 / (q : ℝ) ≤ δ) {xs : List α} (hlen : xs.length ≤ n) :
    (arrayLayout q n xs).Ordered ∧ (arrayLayout q n xs).Fits ⌊(n : ℝ) ^ (1+δ)⌋₊ ∧
      (arrayLayout q n xs).word.Perm xs ∧
      ∀ t, t.Perm xs → linearLength (arrayLayout q n xs).word ≤ arrayRatio q * linearLength t := by
  unfold arrayLayout
  by_cases he : n < arrayCutoff q
  · rw [ite_eq_left he,arrivalLayout_word]
    refine ⟨arrivalLayout_ordered _, ?_,List.Perm.refl _,?_⟩
    · have hδ₀ : 0 ≤ δ := (by positivity : 0 ≤ (3 : ℝ) / q).trans hδ
      have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hN : n ≤ ⌊(n : ℝ) ^ (1+δ)⌋₊ := (Nat.le_floor_iff (by positivity)).mpr (by
        exact (Real.rpow_one (n : ℝ)).ge.trans
          (Real.rpow_le_rpow_of_exponent_le hn₁ (by linarith)))
      exact fun _ hp => (arrivalLayout_fits xs _ hp).trans_le (hlen.trans hN)
    · intro t ht
      refine (arrival_order_fallback hlen ht).trans (mul_le_mul_of_nonneg_right ?_ (linearLength_nonneg _))
      exact (show (n : ℝ) ≤ arrayCutoff q by exact_mod_cast he.le).trans (le_max_left ..)
  · rw [ite_eq_right he]
    have h := arrayState_valid hq hn hlen
    have hspace := arrayState_space q n hq hn hδ (le_of_not_gt he) hlen
    have hG : 0 < 7*q := by omega
    have hok := h.ordered_fits hG
    refine ⟨hok.1,fun p hp => (hok.2 p hp).trans_le hspace,h.word_perm hG,?_⟩
    intro t ht
    exact (arrayState_competitive hq hn hlen ht).trans
      (mul_le_mul_of_nonneg_right (le_max_right ..) (linearLength_nonneg _))

universe u

/-- Theorem thm:array (Polynomial space): the space and competitive-ratio guarantee for the
actual online allocator. Cell numbers are zero-based; their relative order is the array path. -/
theorem polynomial_array_online_tsp_geometric {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∃ A : ∀ {Y : Type u} [MetricSpace Y] [DecidableEq Y],
      ℕ → List Y → Layout Y,
      (∀ {Y : Type u} [MetricSpace Y] [DecidableEq Y] (n : ℕ) (xs : List Y) (x : Y),
        xs.length < n → A n xs ⊆ A n (xs ++ [x])) ∧
      (∀ {Y : Type u} [MetricSpace Y] [DecidableEq Y] (n : ℕ) (xs : List Y), 0 < n → xs.length ≤ n →
        (A n xs).Ordered ∧ (A n xs).Fits ⌊(n : ℝ) ^ (1+δ)⌋₊ ∧ (A n xs).word.Perm xs ∧
        ∀ t, t.Perm xs → linearLength (A n xs).word ≤ C * linearLength t) := by
  obtain ⟨q,hq,he⟩ := exists_exponent_parameter hδ
  exact ⟨arrayRatio q,arrayRatio_pos q,fun {_} [_] [_] n xs => arrayLayout q n xs,
    fun {_} [_] [_] n xs x hl => arrayLayout_legal q n hq (by omega) xs x hl,
    fun {_} [_] [_] n xs hn hl => arrayLayout_valid q n hq hn he hl⟩

end DeterministicInsertion.Extension
