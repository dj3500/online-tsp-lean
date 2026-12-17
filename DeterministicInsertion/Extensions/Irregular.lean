module

public import DeterministicInsertion.Extensions.Precision

/-!
# Irregular sites at every precision (Lemma `lem:irregular`)

For the bilateral flatness numbers of David and Toro (`BilateralAlpha.lean`) we need the bound of
Theorem `thm:precision` (`chart_failure_weight_variable`) not only for chart failures, but for all
sites at which one of the conditions (R1)–(R3) fails at a given precision. Such sites are called
*irregular* (`Irregular`). The bound holds with the same constant, provided that the levels are at
most the length of the curve (`irregular_weight_variable`).

The proof follows the proof of Theorem `thm:precision`:
* `sparse_irregular_sites` is Lemma `lem:sparse-failures` for irregular sites. Its proof splits the
  sites into the same three parts; only the first part (sites near the base point) uses the new
  hypothesis `scale j ≤ F.length`, where the proof for chart failures derived `η r_j < L` from the
  chart failure.
* `separated_weight_of_sparse` is the passage from `4096 r_j`-separated sets to
  `(2/3) r_{j-a}`-separated sets in the proof of Theorem `thm:precision`, for any family of sets
  whose subsets satisfy the sparse bound.
-/

@[expose] public section

open Set
open scoped BigOperators Classical

namespace DeterministicInsertion.Extension

variable {α : Type*} [PseudoMetricSpace α]

/-- A site `z` is *irregular at level `j` and precision `m`* for the closed curve of `F` if it
violates (R1) at level `j` (it is within `1024 r_j` of the base point `F.walk 0`), or some arc of
the curve whose image lies in the closed ball `B(z, 1024 r_j)` is not `(η_m r_j / 100)`-straight
(`BallDefectBound` fails), or `z` is a chart failure at level `j` and precision `m` (its domain
`Dom_j(z)` has no `η_m r_j`-chart). Here `η_m = ε / 2 ^ m = precision m` and `r_j = scale j`.
For `m = 0` this says that one of the conditions (R1)–(R3) of Definition `def:regular` fails. -/
def Irregular (F : TourFrame α) (m : ℕ) (j : ℤ) (z : α) : Prop :=
  dist z (F.walk 0) ≤ 1024 * scale j ∨
    ¬ BallDefectBound F.walk F.length z (1024 * scale j) (precision m * scale j / 100) ∨
    ChartFailure F m j z

/-- The resolution bound `4096 ≤ (η_m / 10^4) r_{90+2m}` used in the telescoping step (a copy of
the private lemma of `Precision.lean`). -/
private theorem resolution_bound' (m : ℕ) :
    4096 ≤ (precision m / 10000) * scale (↑(90 + 2 * m : ℕ) : ℤ) := by
  have h₂ : (2 : ℝ) ^ m ≤ scale (2 * (m : ℤ)) := by
    rw [scale_nat_mul]
    apply pow_le_pow_left₀ (by norm_num)
    norm_num [scale]
  have h₉₀ : (4096 : ℝ) ≤ ε / 10000 * scale 90 := by norm_num [ε, scale]
  have he : (↑(90 + 2 * m : ℕ) : ℤ) = 90 + 2 * (m : ℤ) := by push_cast; rfl
  rw [he, scale_add]
  have hdiv : 1 ≤ scale (2 * (m : ℤ)) / (2 : ℝ) ^ m :=
    (one_le_div (by positivity)).mpr h₂
  calc
    (4096 : ℝ) ≤ ε / 10000 * scale 90 := h₉₀
    _ ≤ (ε / 10000 * scale 90) * (scale (2 * (m : ℤ)) / 2 ^ m) :=
      le_mul_of_one_le_right (by positivity [ε_pos, scale_pos (90 : ℤ)]) hdiv
    _ = _ := by unfold precision; ring

/-- Telescoping of price drops (Lemma `lem:telescoping`), rescaled to the precision `η`: if at
every level `j ∈ J` the drop of `G` between the scales `η r_j / 10^4` and `4096 r_j` pays for
`v j` sites at the rate `η r_j / c`, then `∑ r_j v_j ≤ (c / η) k L` (a copy of the private lemma
of `Precision.lean`). -/
private theorem price_weight' (G : ℝ → ℝ) {L η c : ℝ} (hη : 0 < η) (hc : 0 < c)
    (h₀ : ∀ s, 0 < s → 0 ≤ G s) (hL : ∀ s, 0 < s → G s ≤ L)
    (hm : AntitoneOn G (Ioi 0)) (J : Finset ℤ) (k : ℕ)
    (hk : 4096 ≤ η / 10000 * scale k) (v : ℤ → ℕ)
    (h : ∀ j ∈ J,
      (η * scale j / c) * v j ≤ G (η * scale j / 10000) - G (4096 * scale j)) :
    ∑ j ∈ J, scale j * v j ≤ (c / η) * k * L := by
  have hsum : ∑ j ∈ J, (η / c) * (scale j * v j) ≤
      ∑ j ∈ J, (G (η / 10000 * scale j) - G (4096 * scale j)) := by
    refine Finset.sum_le_sum fun j hj => ?_
    convert h j hj using 1 <;> ring_nf
  rw [← Finset.mul_sum] at hsum
  have ht := hsum.trans (sum_rescaled_price_drops G h₀ hL hm
    (div_pos hη (by norm_num)) (by norm_num : 0 < (4096 : ℝ)) J k hk)
  have hu := mul_le_mul_of_nonneg_left ht (div_nonneg hc.le hη.le)
  have he : (c / η) * (η / c) = 1 := by field_simp
  simpa only [← mul_assoc, he, one_mul] using hu

/-- **Lemma `lem:sparse-failures` for irregular sites.** Let `m ≥ 0` and let `J` be a finite set
of levels with `r_j ≤ L` for all `j ∈ J`. For every `j ∈ J` let `Z j` be a `4096 r_j`-separated
set of sites that are irregular at level `j` and precision `m`. Then
`∑_{j ∈ J} r_j |Z j| ≤ (18903 / ε) (m + 1) 2^m L`.

The proof is that of `sparse_chart_failures`, with `η = η_m` and `k = 90 + 2m`. The sites are
split into three parts:
* the sites with `d(z, o) ≤ 1024 r_j`: at most one per level, by separation, and the levels are
  at most `L`, so they contribute at most `3 L` (`near_start_weight`; here the hypothesis
  `r_j ≤ L` replaces the argument `η r_j < L` for chart failures);
* the remaining sites with an arc in `B(z, 1024 r_j)` that is not `(η r_j / 100)`-straight: they
  contribute at most `(200 / η) k L` (`bend_price_drop_at` and telescoping);
* all other sites: being irregular, they are chart failures, and they contribute at most
  `(10 / η) k L` (`chart_failure_drop_at` and telescoping).
Since `η ≤ 1`, the total is at most `(3 + 210 k) L / η ≤ (18903 / ε) (m + 1) 2^m L`. -/
theorem sparse_irregular_sites (F : TourFrame α) (m : ℕ) (J : Finset ℤ) (Z : ℤ → Finset α)
    (hJ : ∀ j ∈ J, scale j ≤ F.length)
    (hZ : ∀ j ∈ J, ∀ z ∈ Z j, z ∈ F.sites)
    (hsep : ∀ j ∈ J, (↑(Z j) : Set α).Pairwise fun x y => 4096 * scale j < dist x y)
    (hirr : ∀ j ∈ J, ∀ z ∈ Z j, Irregular F m j z) :
    ∑ j ∈ J, scale j * (Z j).card ≤ (18903 / ε) * ((m : ℝ) + 1) * 2 ^ m * F.length := by
  classical
  let η := precision m
  have hη : 0 < η := precision_pos m
  have hη₁ : η ≤ 1 := precision_le_one m
  have hηR (j : ℤ) : η * scale j ≤ scale j :=
    (mul_le_mul_of_nonneg_right hη₁ (scale_pos j).le).trans_eq (one_mul _)
  let near := fun j => (Z j).filter fun z => dist z (F.walk 0) ≤ 1024 * scale j
  let far := fun j => (Z j).filter fun z => 1024 * scale j < dist z (F.walk 0)
  let bent := fun j => (far j).filter fun z =>
    ¬ BallDefectBound F.walk F.length z (1024 * scale j) (η * scale j / 100)
  let straight := fun j => (far j).filter fun z =>
    BallDefectBound F.walk F.length z (1024 * scale j) (η * scale j / 100)
  let k := 90 + 2 * m
  have hnear : ∑ j ∈ J, scale j * (near j).card ≤ 3 * F.length :=
    near_start_weight F.nonneg J near hJ
      (fun j hj => (hsep j hj).mono (Finset.filter_subset _ _))
      (fun j _ z hz => (Finset.mem_filter.mp hz).2)
  obtain ⟨hPn, hPbd, hPm⟩ := walk_partitionPrices F.walk F.nonneg F.speed
  obtain ⟨hHn, hHbd, hHm⟩ := walk_coverPrices F.walk F.nonneg F.speed
  have hb : ∑ j ∈ J, scale j * (bent j).card ≤ (200 / η) * k * F.length := by
    refine price_weight' (partitionPrice F.walk F.length) hη (by norm_num)
      (fun s hs => (hPbd s hs).1) (fun s hs => (hPbd s hs).2) hPm J k (resolution_bound' m) _ ?_
    intro j hj
    exact bend_price_drop_at (mul_pos hη (scale_pos j)) (hηR j) (bent j)
      ((hsep j hj).mono ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)))
      (fun z hz => by rw [← F.closed]; exact (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).2)
      (fun z hz => (Finset.mem_filter.mp hz).2)
      (hPn _ (by positivity [scale_pos j]))
  have hw : ∑ j ∈ J, scale j * (straight j).card ≤ (10 / η) * k * F.length := by
    refine price_weight' (coverPrice (F.walk '' Icc 0 F.length)) hη (by norm_num)
      (fun s hs => (hHbd s hs).1) (fun s hs => (hHbd s hs).2) hHm J k (resolution_bound' m) _ ?_
    intro j hj
    have hm {z : α} (hz : z ∈ straight j) := Finset.mem_filter.mp (Finset.mem_filter.mp hz).1
    have hfail {z : α} (hz : z ∈ straight j) : ChartFailure F m j z := by
      rcases hirr j hj z (hm hz).1 with h | h | h
      · exact absurd h (not_le.mpr (hm hz).2)
      · exact absurd (Finset.mem_filter.mp hz).2 h
      · exact h
    exact chart_failure_drop_at F.continuous (mul_pos hη (scale_pos j)) (hηR j) (straight j)
      ((hsep j hj).mono ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)))
      (fun z hz => F.visited (hZ j hj z (hm hz).1)) (fun z hz => (hm hz).2)
      (fun z hz => by rw [← F.closed]; exact (hm hz).2)
      (fun z hz => (Finset.mem_filter.mp hz).2) (fun z hz => hfail hz)
      (hHn _ (by positivity [scale_pos j]))
  have htotal : ∑ j ∈ J, scale j * (Z j).card ≤
      ∑ j ∈ J, (scale j * (near j).card + scale j * (bent j).card +
        scale j * (straight j).card) := by
    refine Finset.sum_le_sum fun j _ => ?_
    have hs : Z j ⊆ near j ∪ bent j ∪ straight j := by
      intro z hz
      by_cases h : dist z (F.walk 0) ≤ 1024 * scale j
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
          (Or.inl (Finset.mem_filter.mpr ⟨hz, h⟩))))
      have hf : z ∈ far j := Finset.mem_filter.mpr ⟨hz, lt_of_not_ge h⟩
      by_cases hd : BallDefectBound F.walk F.length z (1024 * scale j) (η * scale j / 100)
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hf, hd⟩))
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
          (Or.inr (Finset.mem_filter.mpr ⟨hf, hd⟩))))
    have hc := (Finset.card_le_card hs).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    have hc' : ((Z j).card : ℝ) ≤ (near j).card + (bent j).card + (straight j).card := by
      exact_mod_cast hc
    simpa only [mul_add] using mul_le_mul_of_nonneg_left hc' (scale_pos j).le
  simp only [Finset.sum_add_distrib] at htotal
  have hLη : F.length ≤ F.length / η := le_div_self F.nonneg hη hη₁
  calc
    _ ≤ (3 + 210 * (k : ℝ)) * (F.length / η) := by
      have he : (3 + 210 * (k : ℝ)) * (F.length / η) =
          3 * (F.length / η) + (200 / η) * k * F.length + (10 / η) * k * F.length := by ring
      rw [he]
      exact htotal.trans (add_le_add (add_le_add (hnear.trans (by linarith)) hb) hw)
    _ ≤ (18903 * ((m : ℝ) + 1)) * (F.length / η) := by
      apply mul_le_mul_of_nonneg_right _ (div_nonneg F.nonneg hη.le)
      dsimp [k]
      push_cast
      linarith
    _ = _ := by
      dsimp only [η, precision]
      rw [div_div_eq_mul_div]
      ring

/-- **From sparse to separated sets (the proof of Theorem `thm:precision`).** Let `m, a ≥ 0`,
let `J` be a finite set of levels, and for every `j ∈ J` let `T j` be a `(2/3) r_{j-a}`-separated
set of sites. Suppose that the bound of Lemma `lem:sparse-failures` holds for all families of
`4096 r_j`-separated subsets `Z j ⊆ T j`. Then
`∑_{j ∈ J} r_j |T j| ≤ Π_a (m + 1) 2^m L`, where `Π_a = chartConstant a`.

As in the proof of `chart_failure_weight_variable`: take a `4096 r_j`-net `Z j` of every `T j`
(`exists_separated_net`), and apply the shifted packing lemma (`shifted_enlargement`) with
`A j = Z j`, `K = 4096 r_a`, and `k = 30 + a`. -/
theorem separated_weight_of_sparse (F : TourFrame α) (m a : ℕ)
    (J : Finset ℤ) (T : ℤ → Finset α)
    (hT : ∀ j ∈ J, ∀ z ∈ T j, z ∈ F.sites)
    (hsep : ∀ j ∈ J, (↑(T j) : Set α).Pairwise fun x y => (2 / 3) * scale (j - a) < dist x y)
    (hsparse : ∀ Z : ℤ → Finset α, (∀ j, Z j ⊆ T j) →
      (∀ j ∈ J, (↑(Z j) : Set α).Pairwise fun x y => 4096 * scale j < dist x y) →
      ∑ j ∈ J, scale j * (Z j).card ≤ (18903 / ε) * ((m : ℝ) + 1) * 2 ^ m * F.length) :
    ∑ j ∈ J, scale j * (T j).card ≤ chartConstant a * ((m : ℝ) + 1) * 2 ^ m * F.length := by
  have hnet (j : ℤ) := exists_separated_net (T j)
    (show 0 ≤ 4096 * scale j by positivity [scale_pos j])
  choose Z hZ hZsep hnear using hnet
  have hF : 1 ≤ scale (a : ℤ) := by
    have := scale_strictMono.monotone (Int.natCast_nonneg a)
    simpa [scale] using this
  have hk : 2 * (4096 * scale (a : ℤ)) + 1 ≤ (1 / 16) * scale (↑(30 + a : ℕ) : ℤ) := by
    have h : (8193 : ℝ) ≤ (1 / 16) * scale 30 := by norm_num [scale]
    push_cast
    rw [scale_add]
    linarith [mul_le_mul_of_nonneg_right h (scale_pos a).le]
  have hp := shifted_enlargement F a (show 1 ≤ 4096 * scale (a : ℤ) by linarith)
    J Z T hT hsep (fun j _ z hz => by
      obtain ⟨p, hp, hd⟩ := hnear j z hz
      refine ⟨p, hp, hd.trans_eq ?_⟩
      rw [mul_assoc, mul_comm (scale a), ← scale_add, sub_add_cancel]) (30 + a) hk
  have hs := hsparse Z hZ (fun j _ => hZsep j)
  have hm : 1 ≤ ((m : ℝ) + 1) * 2 ^ m :=
    one_le_mul_of_one_le_of_one_le (by linarith [Nat.cast_nonneg (α := ℝ) m])
      (one_le_pow₀ (by norm_num))
  have hl := le_mul_of_one_le_right
    (show 0 ≤ scale (a : ℤ) * (30 + (a : ℝ)) * F.length by
      positivity [scale_pos (a : ℤ), F.nonneg]) hm
  have hK : 2 * (4096 * scale (a : ℤ)) + 1 = 8192 * scale (a : ℤ) + 1 := by ring
  rw [hK] at hp
  push_cast at hp
  have hn := mul_le_mul_of_nonneg_left hs
    (show 0 ≤ 8192 * scale (a : ℤ) + 1 by positivity [scale_pos (a : ℤ)])
  unfold chartConstant
  nlinarith only [hp, hn, hl]

/-- **Lemma `lem:irregular` (irregular sites at every precision).** Theorem `thm:precision`
holds, with the same constant `Π_a = chartConstant a`, for sets of irregular sites, provided that
the levels are at most the length of the curve: let `m, a ≥ 0`, let `J` be a finite set of levels
with `r_j ≤ L` for all `j ∈ J`, and for every `j ∈ J` let `T j` be a `(2/3) r_{j-a}`-separated set
of sites that are irregular at level `j` and precision `m`. Then
`∑_{j ∈ J} r_j |T j| ≤ Π_a (m + 1) 2^m L`.

The proof of Theorem `thm:precision` (`separated_weight_of_sparse`) uses Lemma
`lem:sparse-failures` only for subsets of the sets `T j`, and these consist of irregular sites, so
`sparse_irregular_sites` applies to them. -/
theorem irregular_weight_variable (F : TourFrame α) (m a : ℕ)
    (J : Finset ℤ) (T : ℤ → Finset α)
    (hJ : ∀ j ∈ J, scale j ≤ F.length)
    (hT : ∀ j ∈ J, ∀ z ∈ T j, z ∈ F.sites)
    (hsep : ∀ j ∈ J, (↑(T j) : Set α).Pairwise fun x y => (2 / 3) * scale (j - a) < dist x y)
    (hirr : ∀ j ∈ J, ∀ z ∈ T j, Irregular F m j z) :
    ∑ j ∈ J, scale j * (T j).card ≤ chartConstant a * ((m : ℝ) + 1) * 2 ^ m * F.length :=
  separated_weight_of_sparse F m a J T hT hsep fun Z hZ hZsep =>
    sparse_irregular_sites F m J Z hJ (fun j hj z hz => hT j hj z (hZ j hz)) hZsep
      (fun j hj z hz => hirr j hj z (hZ j hz))

end DeterministicInsertion.Extension
