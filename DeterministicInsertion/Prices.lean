module

public import DeterministicInsertion.Algorithm

/-! Finite-sum versions of the geometric-scale and price-drop budgets, among them the geometric
sums of Lemma `lem:geometric` (Geometric sums): parts (a) to (d) are `sum_scale_range`,
`sum_scale_at_most`, `sum_scale_below`, and `sum_scale_shifted_weight`. -/

@[expose] public section

open Finset
open scoped BigOperators

namespace DeterministicInsertion

private theorem sum_price_drops_range (G : ℕ → ℝ) {L : ℝ}
    (h₀ : ∀ j, 0 ≤ G j) (hL : ∀ j, G j ≤ L) (n k : ℕ) :
    ∑ i ∈ range n, (G i - G (i + k)) ≤ (k : ℝ) * L := by
  induction k with
  | zero => simp
  | succ k ih =>
    have ht : ∀ i, G i - G (i + (k + 1)) =
        G i - G (i + k) + (G (i + k) - G ((i + 1) + k)) := by
      intro i
      rw [show i + (k + 1) = i + 1 + k by omega]
      ring
    simp_rw [ht, sum_add_distrib]
    rw [sum_range_sub' (fun i => G (i + k)) n, Nat.cast_succ]
    simp only [zero_add]
    linarith [h₀ (n + k), hL k]

theorem sum_price_drops (G : ℤ → ℝ) {L : ℝ}
    (h₀ : ∀ j, 0 ≤ G j) (hL : ∀ j, G j ≤ L) (hm : Antitone G)
    (J : Finset ℤ) (k : ℕ) :
    ∑ j ∈ J, (G j - G (j + k)) ≤ (k : ℝ) * L := by
  classical
  rcases J.eq_empty_or_nonempty with h | h
  · simp [h, mul_nonneg (Nat.cast_nonneg _) ((h₀ 0).trans (hL 0))]
  let a := J.min' h
  let b := J.max' h
  let n := (b - a).toNat + 1
  let e := fun j : ℤ => (j - a).toNat
  have he (j : ℤ) (hj : j ∈ J) : (e j : ℤ) = j - a :=
    Int.toNat_of_nonneg (sub_nonneg.mpr (J.min'_le j hj))
  have hi : Set.InjOn e J := by
    intro x hx y hy hxy
    have hx' := he x hx
    have hy' := he y hy
    omega
  have hs : J.image e ⊆ range n := by
    intro i hi
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hi
    exact mem_range.mpr (Nat.lt_succ_of_le (Int.toNat_le_toNat (sub_le_sub_right (J.le_max' j hj) a)))
  calc
    ∑ j ∈ J, (G j - G (j + k)) ≤
        ∑ i ∈ range n, (G (a + i) - G (a + (i + k : ℕ))) := by
      apply sum_le_sum_of_injOn e hi hs
      · intro j hj
        push_cast
        rw [show a + (e j : ℤ) = j by have := he j hj; omega, ← add_assoc,
          show a + (e j : ℤ) = j by have := he j hj; omega]
      · intro i _ _
        exact sub_nonneg.mpr (hm (by omega))
    _ ≤ (k : ℝ) * L := sum_price_drops_range (fun i => G (a + i)) (fun _ => h₀ _) (fun _ => hL _) _ _

/-- Lemma `lem:geometric` (Geometric sums), part (a), for the levels `j - n < i ≤ j`:
`∑_{i < n} r_{j-i} = 3 (r_j - r_{j-n})`. -/
theorem sum_scale_range (j : ℤ) (n : ℕ) :
    ∑ i ∈ range n, scale (j - i) = 3 * (scale j - scale (j - n)) := by
  have h (i : ℕ) : scale (j - i) = 3 * (scale (j - i) - scale (j - ↑(i + 1))) := by
    rw [show j - ↑(i + 1) = j - (i : ℤ) - 1 by omega, scale_pred]
    ring
  calc
    ∑ i ∈ range n, scale (j - i) =
        3 * ∑ i ∈ range n, (scale (j - i) - scale (j - ↑(i + 1))) := by
      rw [mul_sum]
      exact sum_congr rfl fun i _ => h i
    _ = _ := by rw [sum_range_sub' (fun i => scale (j - i)) n]; simp

/-- Lemma `lem:geometric` (Geometric sums), part (b): if all elements of the finite set `J` are at
most `j`, then `∑_{i ∈ J} r_i ≤ 3 r_j`. -/
theorem sum_scale_at_most (J : Finset ℤ) {j : ℤ} (hj : ∀ i ∈ J, i ≤ j) :
    ∑ i ∈ J, scale i ≤ 3 * scale j := by
  classical
  rcases J.eq_empty_or_nonempty with h | h
  · simp [h, (scale_pos j).le]
  let a := J.min' h
  let n := (j - a).toNat + 1
  let e := fun i : ℤ => (j - i).toNat
  have he (i : ℤ) (hi : i ∈ J) : (e i : ℤ) = j - i :=
    Int.toNat_of_nonneg (sub_nonneg.mpr (hj i hi))
  have hi : Set.InjOn e J := by
    intro x hx y hy hxy
    have hx' := he x hx
    have hy' := he y hy
    omega
  have hs : J.image e ⊆ range n := by
    intro i hi
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hi
    exact mem_range.mpr (Nat.lt_succ_of_le (Int.toNat_le_toNat (sub_le_sub_left (J.min'_le z hz) j)))
  calc
    ∑ i ∈ J, scale i ≤ ∑ i ∈ range n, scale (j - i) := by
      apply sum_le_sum_of_injOn e hi hs
      · intro i hi
        rw [he i hi, sub_sub_cancel]
      · intro i _ _
        exact (scale_pos _).le
    _ ≤ 3 * scale j := by rw [sum_scale_range]; linarith [scale_pos (j - n)]

/-- Lemma `lem:geometric` (Geometric sums), part (c), for every `D ≥ 0`: if `r_j < D` for all
`j ∈ J`, then `∑_{j ∈ J} r_j ≤ 3 D`. -/
theorem sum_scale_below (J : Finset ℤ) {D : ℝ} (hD : 0 ≤ D)
    (h : ∀ j ∈ J, scale j < D) : ∑ j ∈ J, scale j ≤ 3 * D := by
  rcases hD.eq_or_lt with rfl | hp
  · have he : J = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun j hj => ?_
      exact (not_lt_of_ge (scale_pos j).le) (h j hj)
    simp [he]
  have hj (i : ℤ) (hi : i ∈ J) : i ≤ roundUp D hp - 1 := by
    have hil := (roundUp_le_iff D hp i).not.mpr (not_le_of_gt (h i hi))
    omega
  exact (sum_scale_at_most J hj).trans (by linarith [(roundUp_spec D hp).1])

theorem sum_scale_bounded (J : Finset ℤ) {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ j ∈ J, scale j ≤ L) : ∑ j ∈ J, scale j ≤ 3 * L := by
  rcases J.eq_empty_or_nonempty with he | hp
  · simp [he, hL]
  exact (sum_scale_at_most J (fun j hj => J.le_max' j hj)).trans
    (mul_le_mul_of_nonneg_left (h _ (J.max'_mem hp)) (by norm_num))

/-- **Lemma `lem:geometric` (Geometric sums), part (d).** If `J` is a finite set of integers and
`a_j ≥ 0` for `j ∈ J`, then `∑_{j ∈ J, j - 1 ∈ J} r_j a_{j-1} ≤ (3/2) ∑_{j ∈ J} r_j a_j`: substitute
`i = j - 1` and use `r_{i+1} = (3/2) r_i`. -/
theorem sum_scale_shifted_weight (J : Finset ℤ) (a : ℤ → ℝ) (ha : ∀ j ∈ J, 0 ≤ a j) :
    ∑ j ∈ J.filter (fun j => j - 1 ∈ J), scale j * a (j - 1) ≤
      (3 / 2) * ∑ j ∈ J, scale j * a j := by
  rw [mul_sum]
  refine sum_le_sum_of_injOn (fun j => j - 1)
    (fun x _ y _ he => by change x - 1 = y - 1 at he; omega) ?_ ?_ ?_
  · intro i hi
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hi
    exact (mem_filter.mp hj).2
  · intro j _
    rw [scale_pred]
    exact le_of_eq (by ring)
  · exact fun j hj _ => by positivity [scale_pos j, ha j hj]

theorem sum_rescaled_price_drops (G : ℝ → ℝ) {L c C : ℝ}
    (h₀ : ∀ s, 0 < s → 0 ≤ G s) (hL : ∀ s, 0 < s → G s ≤ L)
    (hm : AntitoneOn G (Set.Ioi 0)) (hc : 0 < c) (hC : 0 < C)
    (J : Finset ℤ) (k : ℕ) (hk : C ≤ c * scale k) :
    ∑ j ∈ J, (G (c * scale j) - G (C * scale j)) ≤ (k : ℝ) * L := by
  let P := fun j => G (c * scale j)
  have hp (j : ℤ) : 0 < c * scale j := mul_pos hc (scale_pos j)
  have hanti : Antitone P := fun _ _ h =>
    hm (hp _) (hp _) (mul_le_mul_of_nonneg_left (scale_strictMono.monotone h) hc.le)
  refine (sum_le_sum (g := fun j => P j - P (j + k)) ?_).trans
    (sum_price_drops P (fun j => h₀ _ (hp j)) (fun j => hL _ (hp j)) hanti J k)
  intro j _
  have harg : C * scale j ≤ c * scale (j + k) := by
    calc
      C * scale j ≤ (c * scale k) * scale j := mul_le_mul_of_nonneg_right hk (scale_pos j).le
      _ = c * scale (j + k) := by
        simp only [scale, zpow_add₀ (by norm_num : (3 / 2 : ℝ) ≠ 0)]
        ring
  exact sub_le_sub_left (hm (mul_pos hC (scale_pos j)) (hp _) harg) _

end DeterministicInsertion
