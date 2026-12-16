module

public import DeterministicInsertion.Extensions.BatchCost
public import DeterministicInsertion.Extensions.Schedule
public import DeterministicInsertion.Online

/-! Combining the per-batch cost and space inequalities across epochs. -/

@[expose] public section

open Finset
open scoped BigOperators Classical

namespace DeterministicInsertion.Extension

noncomputable def epochGrowth (n q : ℕ) : ℕ := ⌈(n : ℝ) ^ (1 / (q : ℝ))⌉₊

theorem epochGrowth_bounds {n q : ℕ} (hn : 0 < n) (hq : 0 < q) :
    0 < epochGrowth n q ∧ n ≤ epochGrowth n q ^ q ∧
      (epochGrowth n q : ℝ) ≤ 2 * (n : ℝ) ^ (1 / (q : ℝ)) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hn₁ : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  let t := (n : ℝ) ^ (1 / (q : ℝ))
  have ht : 1 ≤ t := Real.one_le_rpow hn₁ (by positivity)
  have hc : t ≤ (epochGrowth n q : ℝ) := Nat.le_ceil t
  have he : t ^ q = n := by
    change ((n : ℝ) ^ (1 / (q : ℝ))) ^ q = _
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn'.le, one_div_mul_cancel hq'.ne', Real.rpow_one]
  refine ⟨by exact_mod_cast (show 0 < (epochGrowth n q : ℝ) by linarith), ?_, ?_⟩
  · have hh := pow_le_pow_left₀ (show 0 ≤ t by linarith) hc q
    rw [he] at hh
    exact_mod_cast hh
  · have hh := Nat.ceil_lt_add_one (show 0 ≤ t by linarith)
    change _ ≤ 2 * t
    change (epochGrowth n q : ℝ) < t + 1 at hh
    linarith

noncomputable def arrayCutoff (q : ℕ) : ℕ :=
  (1 + 8 * rootCopyBound (7*q) * branchCount (7*q)) ^ q

theorem scheduled_reservations_fit (n q : ℕ) (hn : 0 < n) (hq : 0 < q)
    {δ : ℝ} (hδ : 3 / (q : ℝ) ≤ δ) (hcut : arrayCutoff q ≤ n)
    (B : Finset Batch) (hused : ∀ b ∈ B, 0 < b.used) (husedsum : ∑ b ∈ B, b.used ≤ n)
    (hkeys : Set.InjOn (fun b => (b.level, b.number)) (↑B : Set Batch))
    (hnum : ∀ b ∈ B, b.number ≤ q)
    (hprev : ∀ b ∈ B, b.number ≠ 1 → 1 < b.number ∧
      ∃ c ∈ B, c.level = b.level ∧ c.number + 1 = b.number ∧
        c.used = c.capacity (epochGrowth n q))
    (depth : Batch → ℕ) (hdepth : ∀ b ∈ B, 0 < depth b ∧
      scale (↑(7*q : ℕ) : ℤ) ^ (depth b - 1) ≤ b.capacity (epochGrowth n q))
    (initial : ℕ) (hinit : initial ≤ n) :
    initial + ∑ b ∈ B, rootCopyBound (7*q) * branchCount (7*q) ^ depth b ≤
      ⌊(n : ℝ) ^ (1 + δ)⌋₊ := by
  let s := epochGrowth n q
  let R := rootCopyBound (7*q)
  let U := branchCount (7*q)
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  obtain ⟨hs, hcap, hsp⟩ := epochGrowth_bounds hn hq
  have hp := batch_capacity_sum B s n hused husedsum hkeys hprev
  have hb (b : Batch) (hb : b ∈ B) : U ^ depth b ≤ U * s * b.capacity s := by
    have hpos : 0 < b.capacity s := Nat.pow_pos hs
    have hpow : (b.capacity s : ℝ) ≤ (s : ℝ) ^ q := by
      unfold Batch.capacity
      push_cast
      exact pow_le_pow_right₀ (by exact_mod_cast hs) (hnum b hb)
    have hc := Real.rpow_le_rpow (Nat.cast_nonneg (b.capacity s)) hpow
      (show 0 ≤ 1 / (q : ℝ) by positivity)
    rw [← Real.rpow_natCast (s : ℝ) q, ← Real.rpow_mul (Nat.cast_nonneg s), mul_one_div,
      div_self hq'.ne', Real.rpow_one] at hc
    exact batch_reservation q (depth b) (b.capacity s) s hq (hdepth b hb).1 hpos hc (hdepth b hb).2
  have hres : initial + ∑ b ∈ B, R * U ^ depth b ≤ n + 2 * R * U * s ^ 2 * n := by
    have hsum : ∑ b ∈ B, R * U ^ depth b ≤ (R * U * s) * ∑ b ∈ B, b.capacity s := by
      rw [mul_sum]
      exact sum_le_sum fun b hb' =>
        (Nat.mul_le_mul_left R (hb b hb')).trans_eq (by ring)
    have hfin := Nat.mul_le_mul_left (R * U * s) hp
    exact (Nat.add_le_add hinit (hsum.trans hfin)).trans (le_of_eq (by ring))
  have hpow : (s : ℝ) ^ 2 ≤ 4 * (n : ℝ) ^ (2 / (q : ℝ)) := by
    calc
      _ ≤ (2 * (n : ℝ) ^ (1 / (q : ℝ))) ^ (2 : ℕ) := pow_le_pow_left₀ (Nat.cast_nonneg s) hsp _
      _ = _ := by
        rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (1 / (q : ℝ))) 2, ← Real.rpow_mul hn'.le]
        norm_num only [Nat.cast_ofNat, show (2 : ℝ) ^ (2 : ℕ) = 4 by norm_num]
        rw [show (1 : ℝ) / q * 2 = 2 / q by rw [div_mul_eq_mul_div, one_mul]]
  have hres' : (↑(initial + ∑ b ∈ B, R * U ^ depth b) : ℝ) ≤
      (n : ℝ) + 2 * R * U * (s : ℝ) ^ 2 * n := by exact_mod_cast hres
  have h1 : (1 : ℝ) ≤ (n : ℝ) ^ (2 / (q : ℝ)) :=
    Real.one_le_rpow (by exact_mod_cast hn) (by positivity)
  refine absorb_reservation_constant hn hq hδ hcut (M := 1 + 8*R*U) ?_
  rw [Real.rpow_add hn', Real.rpow_one]
  push_cast
  push_cast at hres'
  have hm := mul_le_mul_of_nonneg_left hpow (show 0 ≤ 2 * (R : ℝ) * U * n by positivity)
  have hm' := mul_le_mul_of_nonneg_left h1 hn'.le
  nlinarith only [hres', hm, hm']

variable {Y : Type*} [MetricSpace Y] [DecidableEq Y]

theorem scheduled_path_estimate {g q : ℕ} {top : ℤ} (B : Finset Batch) (cost : Batch → ℝ)
    (hs : ∀ b ∈ B, b.level ≤ top)
    (hq : ∀ b ∈ B, 1 ≤ b.number ∧ b.number ≤ q)
    (hinj : Set.InjOn (fun b => (b.level,b.number)) (↑B : Set Batch))
    (hc : ∀ b ∈ B, cost b ≤ (3 / 2) * batchConstant g * scale b.level)
    {xs t : List Y} (ht : t.Perm xs)
    (hband : scale top ≤ listCycleLength (onlineTour xs)) :
    ∑ b ∈ B, cost b ≤ 9 * q * batchConstant g * competitiveConstant * linearLength t := by
  have hK : 0 ≤ batchConstant g := by
    unfold batchConstant overflowConstant disorderConstant badConstant exceptionalConstant
    positivity [chartConstant_pos 0, ε_pos, scale_pos (g : ℤ)]
  have he := epoch_length_sum B q top hs hq hinj
  have hguide := onlineTour_competitive ht
  have hopt := cycle_le_twice_linearLength t
  calc
    _ ≤ (3 / 2) * batchConstant g * ∑ b ∈ B, scale b.level := by rw [mul_sum]; exact sum_le_sum hc
    _ ≤ (3 / 2) * batchConstant g * (3 * q * scale top) :=
      mul_le_mul_of_nonneg_left he (by positivity)
    _ ≤ (3 / 2) * batchConstant g * (3 * q * (competitiveConstant * (2 * linearLength t))) := by
      gcongr
      exact hband.trans (hguide.trans (mul_le_mul_of_nonneg_left hopt competitiveConstant_pos.le))
    _ = _ := by ring

theorem exists_exponent_parameter {δ : ℝ} (hδ : 0 < δ) :
    ∃ q : ℕ, 0 < q ∧ 3 / (q : ℝ) ≤ δ := by
  obtain ⟨q,hq⟩ := exists_nat_gt (3 / δ)
  have hq₀ : (0 : ℝ) < q := (div_pos (by norm_num) hδ).trans hq
  exact ⟨q, by exact_mod_cast hq₀, (div_le_iff₀ hq₀).mpr (by
    rw [mul_comm]
    exact ((div_lt_iff₀ hδ).mp hq).le)⟩

omit [DecidableEq Y] in
private theorem distance_from_head_le_path {a b : Y} {r : List Y} (hb : b ∈ a :: r) :
    dist a b ≤ pathFrom a r := by
  induction r generalizing a with
  | nil => rw [List.mem_singleton.mp hb,dist_self]; exact le_rfl
  | cons x r ih =>
    rcases List.mem_cons.mp hb with rfl | hb
    · rw [dist_self]; exact pathFrom_nonneg _ _
    · exact (dist_triangle a x b).trans (add_le_add (le_refl _) (ih hb))

omit [DecidableEq Y] in
theorem distance_le_linearLength {x y : Y} {t : List Y} (hx : x ∈ t) (hy : y ∈ t) :
    dist x y ≤ linearLength t := by
  induction t with
  | nil => exact (List.not_mem_nil hx).elim
  | cons a r ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · exact distance_from_head_le_path hy
    · rcases List.mem_cons.mp hy with he | hy
      · rw [he,dist_comm]; exact distance_from_head_le_path (List.mem_cons_of_mem _ hx)
      · refine (ih hx hy).trans ?_
        exact linearLength_sublist (List.Sublist.cons _ (List.Sublist.refl _))

omit [DecidableEq Y] in
theorem arrival_order_fallback {n : ℕ} {xs t : List Y} (hn : xs.length ≤ n) (ht : t.Perm xs) :
    linearLength xs ≤ (n : ℝ) * linearLength t := by
  have h (r : List Y) (hr : ∀ a ∈ r, a ∈ t) :
      linearLength r ≤ ((r.length - 1 : ℕ) : ℝ) * linearLength t := by
    induction r with
    | nil => simp [linearLength]
    | cons a r ih =>
      cases r with
      | nil => simp [linearLength,pathFrom]
      | cons b r =>
        have h₀ := ih (fun x hx => hr x (List.mem_cons_of_mem _ hx))
        have hp := distance_le_linearLength (hr a List.mem_cons_self) (hr b (by simp))
        have he : (((a :: b :: r).length - 1 : ℕ) : ℝ) =
            (((b :: r).length - 1 : ℕ) : ℝ) + 1 := by simp
        rw [linearLength,pathFrom,he]
        change dist a b + linearLength (b :: r) ≤ _
        linarith
  exact (h xs (fun a ha => ht.mem_iff.mpr ha)).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.sub_le xs.length 1).trans hn) (linearLength_nonneg _))

noncomputable def pieceLengthWithIncoming (before : Option Y) (l : List Y) : ℝ :=
  match before, l with
  | some a, b :: r => dist a b + linearLength (b :: r)
  | _, _ => linearLength l

omit [DecidableEq Y] in
theorem concatenated_batch_cost (before : List Y) (batches : List (List Y)) :
    linearLength (before ++ batches.flatten) = linearLength before +
      ((batches.scanl (fun (l : List Y) b => l ++ b) before).zip batches
        |>.map (fun p => pieceLengthWithIncoming p.1.getLast? p.2)).sum := by
  have h (l r : List Y) :
      linearLength (l ++ r) = linearLength l + pieceLengthWithIncoming l.getLast? r := by
    cases l with
    | nil => simp [linearLength,pieceLengthWithIncoming]
    | cons a l =>
      cases r with
      | nil => simp [pieceLengthWithIncoming,linearLength]
      | cons b r =>
        simp only [List.cons_append,linearLength,pathFrom_append_last]
        have he : (a :: l).getLast? = some (l.getLastD a) := by
          rw [List.getLast?_cons,List.getLastD_eq_getLast?]
        rw [he,pieceLengthWithIncoming,pathFrom,linearLength]
  induction batches generalizing before with
  | nil => simp
  | cons b r ih =>
    simp only [List.flatten_cons,List.scanl_cons,List.zip_cons_cons,List.map_cons,List.sum_cons,← List.append_assoc]
    rw [ih,h]
    ring

end DeterministicInsertion.Extension
