module

public import DeterministicInsertion.Extensions.ArrayTotals
public import DeterministicInsertion.Extensions.GroupedRouting

/-! The depth search and the total reservation bound for the actual scheduler. -/

@[expose] public section

open Finset
open scoped BigOperators Classical

namespace DeterministicInsertion.Extension

theorem exists_batchDepth {g : ℕ} (hg : 0 < g) (N : ℕ) :
    ∃ h : ℕ, 0 < h ∧ (N : ℝ) ≤ scale (g : ℤ) ^ h := by
  have hF : 1 < scale (g : ℤ) := by
    have h := scale_strictMono (show (0 : ℤ) < g by exact_mod_cast hg)
    simpa [scale] using h
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (N : ℝ) hF
  exact ⟨k+1, Nat.succ_pos _, hk.le.trans (pow_le_pow_right₀ hF.le (Nat.le_succ _))⟩

noncomputable def batchDepth (g N : ℕ) : ℕ :=
  if h : 0 < g then Nat.find (exists_batchDepth h N) else 1

theorem batchDepth_spec {g N : ℕ} (hg : 0 < g) (hN : 0 < N) :
    0 < batchDepth g N ∧ (N : ℝ) ≤ scale (g : ℤ) ^ (batchDepth g N) ∧
      scale (g : ℤ) ^ (batchDepth g N - 1) ≤ N := by
  rw [batchDepth, dite_eq_left hg]
  obtain ⟨h,h'⟩ := Nat.find_spec (exists_batchDepth hg N)
  refine ⟨h,h',?_⟩
  by_cases he : Nat.find (exists_batchDepth hg N) - 1 = 0
  · rw [he,pow_zero]
    exact_mod_cast hN
  · apply (not_le.mp ?_).le
    intro hn
    exact Nat.find_min (exists_batchDepth hg N) (by omega) ⟨Nat.pos_of_ne_zero he,hn⟩

theorem guided_batch_bottom {g N : ℕ} (hg : 0 < g) (hN : 0 < N) (top : ℤ) :
    (N : ℝ) * scale (top - (g : ℤ) * batchDepth g N) ≤ scale top := by
  rcases batchDepth_spec hg hN with ⟨_,hN',_⟩
  rw [← scale_nat_mul] at hN'
  exact (mul_le_mul_of_nonneg_right hN' (scale_pos _).le).trans_eq (by
    rw [mul_comm, ← scale_add, sub_add_cancel])

theorem schedule_nodup_keys {s q : ℕ} {l : List Batch} (h : ScheduleValid s q l) :
    l.Nodup ∧ Set.InjOn (fun b => (b.level,b.number)) (↑l.toFinset : Set Batch) := by
  have hn : (l.map Batch.key).Nodup := List.pairwise_map.mpr (h.1.imp fun h => ne_of_gt h)
  refine ⟨hn.of_map _, ?_⟩
  intro a ha b hb he
  exact (List.nodup_map_iff_inj_on (hn.of_map _)).mp hn _ (List.mem_toFinset.mp ha) _
    (List.mem_toFinset.mp hb) (congrArg toLex he)

theorem schedule_reservation_bound {n q : ℕ} (hn : 0 < n) (hq : 0 < q)
    {δ : ℝ} (hδ : 3 / (q : ℝ) ≤ δ) (hcut : arrayCutoff q ≤ n)
    (js : List ℤ) (initial : ℕ) (hN : initial + js.length ≤ n)
    (hord : js.Pairwise (· ≤ ·)) :
    initial + ∑ b ∈ (schedule (epochGrowth n q) js).toFinset,
      rootCopyBound (7*q) * branchCount (7*q) ^ batchDepth (7*q) (b.capacity (epochGrowth n q)) ≤
      ⌊(n : ℝ) ^ (1 + δ)⌋₊ := by
  let s := epochGrowth n q
  let l := schedule s js
  obtain ⟨hs,hcap,hs'⟩ := epochGrowth_bounds hn hq
  have h := schedule_valid hs hq hcap js (by omega) hord
  have ⟨hnd,hkey⟩ := schedule_nodup_keys h
  apply scheduled_reservations_fit n q hn hq hδ hcut _ ?_ ?_ hkey ?_ ?_ _ ?_ initial (by omega)
  · intro b hb
    exact (h.2.1 b (List.mem_toFinset.mp hb)).2.2.1
  · rw [List.sum_toFinset _ hnd,schedule_used]
    omega
  · intro b hb
    exact (h.2.1 b (List.mem_toFinset.mp hb)).2.1
  · intro b hb ht
    have hn' := (h.2.1 b (List.mem_toFinset.mp hb)).1
    obtain ⟨c,hc,he,hk,hu⟩ := h.2.2 b (List.mem_toFinset.mp hb) ht
    exact ⟨by omega,c,List.mem_toFinset.mpr hc,he,hk,hu⟩
  · intro b hb
    obtain ⟨h₀,_,h₁⟩ := batchDepth_spec (show 0 < 7*q by omega) (N := b.capacity s) (Nat.pow_pos hs)
    exact ⟨h₀,h₁⟩

end DeterministicInsertion.Extension
