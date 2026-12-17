module

public import DeterministicInsertion.LowerBound.ArraySpace.Input

/-!
# The analysis of one epoch

Consider an epoch at the scale `0 < D < 1` that starts after the input `P`, whose requests are
distinct and lie in `(0, D / 4]` (`EpochStart`), and suppose that the randomized algorithm is
`c`-competitive in expectation on the inputs of at most `n - 2` distinct requests in `(0, 1)`
(`Competitive`). We write `L_j` for the array after the stages `1, …, j` of the epoch, that is,
after the input `P ++ stagePoints b D j`, and `E_j` for the expected value over the outcomes `ω`
of a function of `L_j`. The gaps of an array are classified by `largeInd` (large), `largeCCInd`
(large current-current), `smallCCInd` (small current-current) and `mixedInd` (mixed); `gapLen` is
the length of a gap, and `smallCCLen` the length of a small current-current gap.

1. *Cost and mixed gaps* (`expect_cost_le`, `expect_mixed_le`). The requests of
   `P ++ stagePoints b D j` are distinct and lie in `(0, D]`, so visiting them in increasing
   order costs at most `D`, and `E_j[cost] ≤ c D`. A mixed gap joins a current point (at least
   `D / 2`) with an earlier one (at most `D / 4`), so it has length at least `D / 4`
   (`mixed_le_gapLen`), and `E_j[#mixed gaps] ≤ 4 c`.
2. *Many current-current gaps* (`countP_cur`, `cur_le_kinds`, `countP_sub_one_le_gapSum`). The
   `b ^ j + 1` current entries of `L_j` are the left endpoints of at least `b ^ j` gaps, and
   these gaps are current-current (small or large) or mixed. Similarly, `L_j` has at most `b ^ j`
   current-current gaps (`smallCCInd_le`, `gapSum_le_countP_sub_one`).
3. *Small current-current gaps get longer* (`chain_bound`, `stage_pointwise`,
   `expect_stage_step`, `exists_endStage`). Let `S_j` and `N_j` be the total length and the number
   of the small current-current gaps of `L_j`, and `δ = D / (2 b ^ j)` the spacing of the grid of
   stage `j`. In `L_j`, every small current-current gap of `L_(j-1)` is subdivided by current
   points into at most `h` small current-current gaps of at least the same total length (triangle
   inequality), and every other small current-current gap joins two distinct grid points, so it
   has length at least `δ` (`pairwise_sep`). Hence `S_j - δ N_j ≥ S_(j-1) - h δ N_(j-1)`, where
   `N_(j-1) ≤ b ^ (j - 1)`. If the epoch does not end at stage `j`, that is,
   `E_j[#large current-current gaps] < b ^ j / 2`, then by 1 and 2
   `E_j[N_j] > b ^ j / 2 - 4 c`, and therefore `E_j[S_j] ≥ E_(j-1)[S_(j-1)] + D / 16`, by the
   choice `4 h ≤ b` and `32 c ≤ b`. Since `S_j` is at most the cost, `E_j[S_j] ≤ c D`, so the
   epoch ends at some stage `j ≤ k` because `k > 16 c`.
4. *Large gaps accumulate* (`epoch_pointwise`, `expect_epoch_step`). In the array at the end of
   the epoch, every large gap of the array at the start of the epoch either survives, or receives
   current points and leaves a mixed gap at its left end; the large current-current gaps are new.
   So the expected number of large gaps grows by at least `b ^ J / 2 - 4 c ≥ (b ^ J + 1) / 8`,
   where `J` is the last stage of the epoch, and `b ^ J + 1` is its number of requests.
-/

@[expose] public section

open MeasureTheory

namespace DeterministicInsertion.LowerBound.ArraySpace

/-! ### Kinds of gaps -/

/-- The length of the gap `(x, y)`: the distance between the points of `x` and `y`. -/
noncomputable def gapLen (x y : ℕ × ℝ) : ℝ := |x.2 - y.2|

/-- The indicator of a *small current-current* gap: both endpoints are current, and fewer than
`h` empty cells lie between them. -/
noncomputable def smallCCInd (h : ℕ) (D : ℝ) (x y : ℕ × ℝ) : ℝ :=
  if cur D x = true ∧ cur D y = true ∧ y.1 ≤ x.1 + h then 1 else 0

/-- The length of a small current-current gap, and `0` for the other gaps. -/
noncomputable def smallCCLen (h : ℕ) (D : ℝ) (x y : ℕ × ℝ) : ℝ :=
  if cur D x = true ∧ cur D y = true ∧ y.1 ≤ x.1 + h then |x.2 - y.2| else 0

/-- The indicator of a *mixed* gap: exactly one endpoint is current. -/
noncomputable def mixedInd (D : ℝ) (x y : ℕ × ℝ) : ℝ := if cur D x ≠ cur D y then 1 else 0

variable {h : ℕ} {D : ℝ}

/-- An entry is current exactly when its point is at least `D / 2`. -/
theorem cur_eq_true {e : ℕ × ℝ} : cur D e = true ↔ D / 2 ≤ e.2 := by
  simp [cur]

theorem cur_eq_false {e : ℕ × ℝ} : cur D e = false ↔ e.2 < D / 2 := by
  simp [cur]

/-- The length of the path from the point of `a` through the points of `L` is the sum of the
lengths of the gaps of `a :: L`. -/
theorem spacePathLength_map_snd :
    ∀ (a : ℕ × ℝ) (L : List (ℕ × ℝ)),
      spacePathLength a.2 (L.map Prod.snd) = gapSum gapLen (a :: L)
  | a, [] => by simp [spacePathLength]
  | a, b :: L => by
    simp [spacePathLength, spacePathLength_map_snd b L, gapLen, Real.dist_eq]

/-- The length of the path read from the array is the sum of the lengths of its gaps. -/
theorem spaceLinearLength_map_snd (L : List (ℕ × ℝ)) :
    spaceLinearLength (L.map Prod.snd) = gapSum gapLen L := by
  cases L with
  | nil => simp [spaceLinearLength]
  | cons a L => simp [spaceLinearLength, spacePathLength_map_snd]

/-- The total length of the small current-current gaps is nonnegative and at most the length of
the path: `0 ≤ smallCCLen h D x y ≤ gapLen x y` for every gap. -/
theorem smallCCLen_nonneg (x y : ℕ × ℝ) : 0 ≤ smallCCLen h D x y := by
  unfold smallCCLen
  split_ifs <;> simp

theorem smallCCLen_le_gapLen (x y : ℕ × ℝ) : smallCCLen h D x y ≤ gapLen x y := by
  unfold smallCCLen gapLen
  split_ifs <;> simp

/-- A large current-current gap is large. -/
theorem largeCCInd_le_largeInd (x y : ℕ × ℝ) : largeCCInd h D x y ≤ largeInd h x y := by
  unfold largeCCInd largeInd
  split_ifs <;> simp_all

/-- Indicators are at most `1` and nonnegative. -/
theorem largeInd_le_one (x y : ℕ × ℝ) : largeInd h x y ≤ 1 := by
  unfold largeInd
  split_ifs <;> norm_num

theorem mixedInd_nonneg (x y : ℕ × ℝ) : 0 ≤ mixedInd D x y := by
  unfold mixedInd
  split_ifs <;> norm_num

/-- A gap whose left endpoint is current is current-current (small or large) or mixed. -/
theorem cur_le_kinds (x y : ℕ × ℝ) :
    (if cur D x = true then 1 else 0 : ℝ) ≤
      smallCCInd h D x y + largeCCInd h D x y + mixedInd D x y := by
  unfold smallCCInd largeCCInd mixedInd
  cases hx : cur D x <;> cases hy : cur D y <;> simp only [Bool.false_eq_true, ne_eq,
    not_true_eq_false, not_false_eq_true, true_and, false_and, and_false, ite_false, ite_true,
    reduceCtorEq] <;> (try split_ifs) <;> first | (exfalso; omega) | norm_num

/-- A small current-current gap has two current endpoints. -/
theorem smallCCInd_le (x y : ℕ × ℝ) :
    smallCCInd h D x y ≤ if cur D x = true ∧ cur D y = true then 1 else 0 := by
  unfold smallCCInd
  split_ifs <;> simp_all

/-- A mixed gap joins a current point, at least `D / 2`, with a point that is not current; if the
latter is at most `D / 4`, the gap has length at least `D / 4`. -/
theorem mixed_le_gapLen {x y : ℕ × ℝ} (hx : cur D x = false → x.2 ≤ D / 4)
    (hy : cur D y = false → y.2 ≤ D / 4) : D / 4 * mixedInd D x y ≤ gapLen x y := by
  unfold mixedInd gapLen
  split_ifs with hxy
  · rw [mul_one]
    cases hcx : cur D x <;> cases hcy : cur D y <;> simp only [hcx, hcy, ne_eq,
      not_true_eq_false] at hxy
    · have h₁ := hx hcx
      have h₂ := cur_eq_true.1 hcy
      rw [abs_sub_comm]
      exact le_trans (by linarith) (le_abs_self _)
    · have h₁ := cur_eq_true.1 hcx
      have h₂ := hy hcy
      exact le_trans (by linarith) (le_abs_self _)
  · simp

/-! ### Pointwise facts about the arrays during an epoch -/

/-- If the points of the array are the requests of `P ++ E`, where the points of `P` are not
current and those of `E` are, then the array has `E.length` current entries. -/
theorem countP_cur {L : List (ℕ × ℝ)} {P E : List ℝ} (hL : (L.map Prod.snd).Perm (P ++ E))
    (hP : ∀ x ∈ P, x < D / 2) (hE : ∀ x ∈ E, D / 2 ≤ x) : L.countP (cur D) = E.length := by
  have e : L.countP (cur D) = (L.map Prod.snd).countP (fun x => decide (D / 2 ≤ x)) := by
    rw [List.countP_map]
    rfl
  have hP' : P.countP (fun x => decide (D / 2 ≤ x)) = 0 :=
    List.countP_eq_zero.2 fun x hx => by simpa using hP x hx
  have hE' : E.countP (fun x => decide (D / 2 ≤ x)) = E.length :=
    List.countP_eq_length.2 fun x hx => by simpa using hE x hx
  rw [e, hL.countP_eq, List.countP_append, hP', hE', zero_add]

/-- If moreover the requests of `E` are distinct and at distance at least `δ` from each other,
then any two current entries of the array are at distance at least `δ`. -/
theorem pairwise_sep {L : List (ℕ × ℝ)} {P E : List ℝ} {δ : ℝ}
    (hL : (L.map Prod.snd).Perm (P ++ E)) (hP : ∀ x ∈ P, x < D / 2) (hEn : E.Nodup)
    (hE : ∀ x ∈ E, D / 2 ≤ x) (hsep : ∀ x ∈ E, ∀ y ∈ E, x ≠ y → δ ≤ |x - y|) :
    L.Pairwise fun x y => cur D x = true → cur D y = true → δ ≤ |x.2 - y.2| := by
  have h₁ : ((L.filter (cur D)).map Prod.snd).Perm E := by
    have := hL.filter (fun x => decide (D / 2 ≤ x))
    have hP' : P.filter (fun x => decide (D / 2 ≤ x)) = [] :=
      List.filter_eq_nil_iff.2 fun x hx => by simpa using hP x hx
    have hE' : E.filter (fun x => decide (D / 2 ≤ x)) = E :=
      List.filter_eq_self.2 fun x hx => by simpa using hE x hx
    rw [List.filter_append, hP', hE', List.nil_append, List.filter_map] at this
    exact this
  have h₂ : (L.filter (cur D)).Pairwise fun x y => x.2 ≠ y.2 :=
    List.pairwise_map.1 (h₁.nodup_iff.2 hEn)
  have hmem : ∀ x ∈ L, cur D x = true → x.2 ∈ E := by
    intro x hx hcx
    have : x.2 ∈ P ++ E := hL.subset (List.mem_map_of_mem hx)
    rcases List.mem_append.1 this with h | h
    · exact absurd (hP _ h) (not_lt.2 (cur_eq_true.1 hcx))
    · exact h
  refine (List.pairwise_filter.1 h₂).imp_of_mem fun hx hy hxy hcx hcy => ?_
  exact hsep _ (hmem _ hx hcx) _ (hmem _ hy hcy) (hxy hcx hcy)

/-- **Subdividing a small current-current gap.** Let `a, m, b` be a block of current entries in
increasing order of cells, with `b.1 ≤ a.1 + h`, so that all its gaps are small
current-current gaps. Then the gaps of the block, each counted with its length minus `δ`, sum to
at least `|a.2 - b.2| - δ (b.1 - a.1)`: by the triangle inequality their lengths sum to at least
`|a.2 - b.2|`, and there are at most `b.1 - a.1` of them. -/
theorem chain_bound {δ : ℝ} (hδ : 0 ≤ δ) :
    ∀ (a b : ℕ × ℝ) (m : List (ℕ × ℝ)), (a :: (m ++ [b])).Pairwise (fun x y => x.1 < y.1) →
      (∀ e ∈ a :: (m ++ [b]), cur D e = true) → b.1 ≤ a.1 + h →
      |a.2 - b.2| - δ * ((b.1 : ℝ) - a.1) ≤
        gapSum (fun x y => smallCCLen h D x y - δ * smallCCInd h D x y) (a :: (m ++ [b]))
  | a, b, [], hs, hc, hab => by
    simp only [List.nil_append, gapSum_cons_cons, gapSum_singleton, add_zero]
    have hlt : a.1 < b.1 := List.rel_of_pairwise_cons hs (by simp)
    have hca := hc a (by simp)
    have hcb := hc b (by simp)
    have e₁ : smallCCLen h D a b = |a.2 - b.2| := ite_eq_left ⟨hca, hcb, hab⟩
    have e₂ : smallCCInd h D a b = 1 := ite_eq_left ⟨hca, hcb, hab⟩
    have : (a.1 : ℝ) + 1 ≤ b.1 := by exact_mod_cast hlt
    rw [e₁, e₂]
    nlinarith
  | a, b, v :: m, hs, hc, hab => by
    simp only [List.cons_append, gapSum_cons_cons]
    have hav : a.1 < v.1 := List.rel_of_pairwise_cons hs (by simp)
    have hvb : v.1 < b.1 := List.rel_of_pairwise_cons hs.of_cons (by simp)
    have ih := chain_bound hδ v b m hs.of_cons (fun e he => hc e (List.mem_cons_of_mem _ he))
      (by omega)
    have hca := hc a (by simp)
    have hcv := hc v (by simp)
    have hsmall : v.1 ≤ a.1 + h := by omega
    have e₁ : smallCCLen h D a v = |a.2 - v.2| := ite_eq_left ⟨hca, hcv, hsmall⟩
    have e₂ : smallCCInd h D a v = 1 := ite_eq_left ⟨hca, hcv, hsmall⟩
    rw [e₁, e₂]
    have tri : |a.2 - b.2| ≤ |a.2 - v.2| + |v.2 - b.2| := abs_sub_le _ _ _
    have : (a.1 : ℝ) + 1 ≤ v.1 := by exact_mod_cast hav
    have : 0 ≤ δ * ((v.1 : ℝ) - a.1 - 1) := mul_nonneg hδ (by linarith)
    nlinarith

/-- **Step 3, pointwise.** Let `L` be the array after a stage and `L₀ = L.filter old` the array
before it, where the new entries (`old e = false`) are current, and any two current entries of
`L` are at distance at least `δ`. Then `S - δ N ≥ S₀ - h δ N₀`, where `S`, `S₀` are the total
lengths and `N`, `N₀` the numbers of the small current-current gaps of `L` and `L₀`. -/
theorem stage_pointwise {δ : ℝ} (hδ : 0 ≤ δ) {L L₀ : List (ℕ × ℝ)} (old : ℕ × ℝ → Bool)
    (hL : L.Pairwise fun x y => x.1 < y.1)
    (hsep : L.Pairwise fun x y => cur D x = true → cur D y = true → δ ≤ |x.2 - y.2|)
    (hfilter : L.filter old = L₀) (hnew : ∀ e ∈ L, old e = false → cur D e = true) :
    gapSum (smallCCLen h D) L₀ - h * δ * gapSum (smallCCInd h D) L₀ ≤
      gapSum (smallCCLen h D) L - δ * gapSum (smallCCInd h D) L := by
  have h₁ : L.IsChain fun x y => 0 ≤ smallCCLen h D x y - δ * smallCCInd h D x y := by
    refine hsep.isChain.imp fun {x y} hxy => ?_
    unfold smallCCLen smallCCInd
    split_ifs with hs
    · linarith [hxy hs.1 hs.2.1]
    · simp
  have key := gapSum_filter_le old
    (F₀ := fun x y => smallCCLen h D x y - h * δ * smallCCInd h D x y) h₁ ?_
  · rw [hfilter, gapSum_sub, gapSum_const_mul, gapSum_sub, gapSum_const_mul] at key
    exact key
  intro a b m hinf _ _ hm
  by_cases hs : cur D a = true ∧ cur D b = true ∧ b.1 ≤ a.1 + h
  · have e₁ : smallCCLen h D a b = |a.2 - b.2| := ite_eq_left hs
    have e₂ : smallCCInd h D a b = 1 := ite_eq_left hs
    simp only [e₁, e₂, mul_one]
    have hc : ∀ e ∈ a :: (m ++ [b]), cur D e = true := by
      intro e he
      rcases List.mem_cons.1 he with rfl | he
      · exact hs.1
      rcases List.mem_append.1 he with he | he
      · exact hnew e (hinf.subset (List.mem_cons_of_mem _ (List.mem_append_left _ he))) (hm e he)
      · rw [List.mem_singleton.1 he]
        exact hs.2.1
    have hb := chain_bound (h := h) hδ a b m (hL.sublist hinf.sublist) hc hs.2.2
    have : ((b.1 : ℝ) - a.1) ≤ h := by
      have : (b.1 : ℝ) ≤ a.1 + h := by exact_mod_cast hs.2.2
      linarith
    nlinarith
  · have e₁ : smallCCLen h D a b = 0 := ite_eq_right hs
    have e₂ : smallCCInd h D a b = 0 := ite_eq_right hs
    simp only [e₁, e₂, mul_zero, sub_zero]
    exact gapSum_nonneg (h₁.infix hinf)

/-- **Step 4, pointwise.** Let `L` be the array at the end of an epoch and `L₀` the array at its
start, consisting of the entries of `L` that are not current. Every large gap of `L₀` either is
a gap of `L`, or receives current entries and leaves a mixed gap of `L` at its left end; so the
number of large gaps of `L₀` is at most the number of large gaps of `L` that are not
current-current plus the number of mixed gaps of `L`. -/
theorem epoch_pointwise {L L₀ : List (ℕ × ℝ)} (hfilter : L.filter (fun e => !cur D e) = L₀) :
    gapSum (largeInd h) L₀ ≤
      gapSum (largeInd h) L - gapSum (largeCCInd h D) L + gapSum (mixedInd D) L := by
  have hF : ∀ x y, 0 ≤ largeInd h x y - largeCCInd h D x y + mixedInd D x y := fun x y => by
    linarith [largeCCInd_le_largeInd (h := h) (D := D) x y, mixedInd_nonneg (D := D) x y]
  have h₁ : L.IsChain fun x y => 0 ≤ largeInd h x y - largeCCInd h D x y + mixedInd D x y :=
    (List.pairwise_of_forall fun x y => hF x y).isChain
  have key := gapSum_filter_le (fun e => !cur D e) (F₀ := largeInd h) h₁ ?_
  · rw [hfilter, gapSum_add, gapSum_sub] at key
    exact key
  intro a b m _ ha hb hm
  simp only [Bool.not_eq_eq_eq_not, Bool.not_true] at ha hb
  cases m with
  | nil =>
    simp only [List.nil_append, gapSum_cons_cons, gapSum_singleton, add_zero]
    have e₁ : largeCCInd h D a b = 0 := ite_eq_right (by simp [ha])
    have e₂ : mixedInd D a b = 0 := ite_eq_right (by simp [ha, hb])
    rw [e₁, e₂]
    ring_nf
    exact le_rfl
  | cons v m =>
    simp only [List.cons_append, gapSum_cons_cons]
    have hv : cur D v = true := by simpa using hm v List.mem_cons_self
    have e₁ : largeCCInd h D a v = 0 := ite_eq_right (by simp [ha])
    have e₂ : mixedInd D a v = 1 := ite_eq_left (by simp [ha, hv])
    rw [e₁, e₂]
    have := gapSum_nonneg (l := v :: (m ++ [b])) (List.pairwise_of_forall fun x y => hF x y).isChain
    linarith [largeInd_le_one (h := h) a b, largeInd_nonneg h a v]

/-! ### Expectations during an epoch -/

/-- The standing assumptions on an epoch at the scale `D` that starts after the input `P`: the
scale satisfies `0 < D < 1`, the requests of `P` are distinct and lie in `(0, D / 4]`, and the
input after the `k` stages of the epoch, of length at most `P.length + b ^ k + 1`, still has at
most `n - 2` requests. -/
structure EpochStart (n k b : ℕ) (P : List ℝ) (D : ℝ) : Prop where
  pos : 0 < D
  lt_one : D < 1
  b_pos : 0 < b
  nodup : P.Nodup
  bounds : ∀ x ∈ P, 0 < x ∧ x ≤ D / 4
  length_le : P.length + b ^ k + 3 ≤ n

namespace EpochStart

variable {n k b : ℕ} {P : List ℝ}

/-- The requests before the epoch are not current. -/
theorem lt_half (he : EpochStart n k b P D) {x : ℝ} (hx : x ∈ P) : x < D / 2 := by
  linarith [(he.bounds x hx).2, he.pos]

/-- After every stage `j ≤ k` of the epoch, at most `n - 2` requests have arrived. -/
theorem length_stage_add_two_le (he : EpochStart n k b P D) {j : ℕ} (hj : j ≤ k) :
    (P ++ stagePoints b D j).length + 2 ≤ n := by
  have h₁ := length_stagePoints_le he.b_pos he.pos j
  have h₂ : b ^ j ≤ b ^ k := Nat.pow_le_pow_right he.b_pos hj
  have h₃ := he.length_le
  rw [List.length_append]
  omega

/-- After every stage `j ≤ k` of the epoch, at most `n` requests have arrived. -/
theorem length_stage_le (he : EpochStart n k b P D) {j : ℕ} (hj : j ≤ k) :
    (P ++ stagePoints b D j).length ≤ n := by
  have := he.length_stage_add_two_le hj
  omega

/-- After every stage of the epoch, all the requests lie in `(0, D]`. -/
theorem stage_bounds (he : EpochStart n k b P D) {j : ℕ} {x : ℝ}
    (hx : x ∈ P ++ stagePoints b D j) : 0 < x ∧ x ≤ D := by
  rcases List.mem_append.1 hx with hx | hx
  · exact ⟨(he.bounds x hx).1, by linarith [(he.bounds x hx).2, he.pos]⟩
  · obtain ⟨h₁, h₂⟩ := stagePoints_bounds he.b_pos he.pos hx
    exact ⟨by linarith [he.pos], h₂⟩

/-- After every stage of the epoch, the requests are distinct: those of `P` are distinct and not
current, and those of the epoch are distinct and current. -/
theorem nodup_stage (he : EpochStart n k b P D) (j : ℕ) : (P ++ stagePoints b D j).Nodup := by
  refine List.nodup_append.2 ⟨he.nodup, (stagePoints_spec he.b_pos he.pos j).1, ?_⟩
  intro x hx y hy hxy
  subst hxy
  exact absurd (stagePoints_bounds he.b_pos he.pos hy).1 (not_le.2 (he.lt_half hx))

end EpochStart

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {A : Ω → List ℝ → List (ℕ × ℝ)} {n : ℕ} {M c : ℝ} {k b : ℕ} {P : List ℝ}

omit [IsProbabilityMeasure μ] in
/-- **Step 1: the cost.** After every stage `j ≤ k` of the epoch, the expected length of the path
read from the array is at most `c D`, since visiting the requests, which are distinct and lie in
`(0, D]` (so in `(0, 1)`), in increasing order costs at most `D`. This is the only use of the
competitiveness of the algorithm in the proof. -/
theorem expect_cost_le (hcomp : Competitive μ A n c) (hc : 0 ≤ c)
    (he : EpochStart n k b P D) {j : ℕ} (hj : j ≤ k) :
    expect μ A (P ++ stagePoints b D j) (gapSum gapLen) ≤ c * D := by
  set X := P ++ stagePoints b D j
  set t := X.insertionSort (· ≤ ·)
  have ht : t.Perm X := List.perm_insertionSort _ _
  have hsorted : t.Pairwise (· ≤ ·) := List.pairwise_insertionSort _ _
  have h₁ := hcomp X t (he.length_stage_add_two_le hj) (he.nodup_stage j)
    (fun x hx => ⟨(he.stage_bounds hx).1, (he.stage_bounds hx).2.trans_lt he.lt_one⟩) ht
  have h₂ : spaceLinearLength t ≤ D :=
    spaceLinearLength_le_of_sorted he.pos.le hsorted
      (fun x hx => (he.stage_bounds (ht.subset hx)).1.le)
      (fun x hx => (he.stage_bounds (ht.subset hx)).2)
  calc expect μ A X (gapSum gapLen)
      = ∫ ω, spaceLinearLength ((A ω X).map Prod.snd) ∂μ := by
        simp only [expect, spaceLinearLength_map_snd]
    _ ≤ c * spaceLinearLength t := h₁
    _ ≤ c * D := mul_le_mul_of_nonneg_left h₂ hc

/-- **Step 1: mixed gaps.** After every stage `j ≤ k` of the epoch, the expected number of mixed
gaps is at most `4 c`: every mixed gap has length at least `D / 4` (`mixed_le_gapLen`), and the
expected cost is at most `c D` (`expect_cost_le`). -/
theorem expect_mixed_le (hA : IsRandomArrayAlg n M A) (hcomp : Competitive μ A n c)
    (hc : 0 ≤ c) (he : EpochStart n k b P D) {j : ℕ} (hj : j ≤ k) :
    expect μ A (P ++ stagePoints b D j) (gapSum (mixedInd D)) ≤ 4 * c := by
  set X := P ++ stagePoints b D j
  have hX := he.length_stage_le hj
  have hpt : ∀ ω, D / 4 * gapSum (mixedInd D) (A ω X) ≤ gapSum gapLen (A ω X) := by
    intro ω
    have hperm := (hA.fits ω X hX).2.2
    have hold : ∀ e ∈ A ω X, cur D e = false → e.2 ≤ D / 4 := by
      intro e he' hce
      rcases List.mem_append.1 (hperm.subset (List.mem_map_of_mem he')) with hx | hx
      · exact (he.bounds _ hx).2
      · exact absurd (stagePoints_bounds he.b_pos he.pos hx).1
          (not_le.2 (cur_eq_false.1 hce))
    rw [← gapSum_const_mul]
    apply gapSum_mono
    exact (List.pairwise_of_forall_mem_list fun x hx y hy =>
      mixed_le_gapLen (hold x hx) (hold y hy)).isChain
  have h₁ : D / 4 * expect μ A X (gapSum (mixedInd D)) ≤ expect μ A X (gapSum gapLen) := by
    rw [← expect_const_mul]
    exact expect_mono hA hX hX hpt
  have h₂ := expect_cost_le hcomp hc he hj
  have hD := he.pos
  by_contra hlt
  push Not at hlt
  have : D / 4 * (4 * c) < D / 4 * expect μ A X (gapSum (mixedInd D)) :=
    mul_lt_mul_of_pos_left hlt (by positivity)
  linarith

/-- **Steps 2 and 3.** If the epoch does not end at stage `j + 1 ≤ k`, that is, the expected
number of large current-current gaps after it is less than `b ^ (j + 1) / 2`, then the expected
total length of the small current-current gaps grows by at least `D / 16` in this stage. -/
theorem expect_stage_step (hA : IsRandomArrayAlg n M A) (hcomp : Competitive μ A n c)
    (hc : 0 ≤ c) (hb : 32 * c ≤ b) (hh : 4 * h ≤ b) (he : EpochStart n k b P D) {j : ℕ}
    (hj : j + 1 ≤ k)
    (hlarge : expect μ A (P ++ stagePoints b D (j + 1)) (gapSum (largeCCInd h D)) <
      (b ^ (j + 1) : ℝ) / 2) :
    expect μ A (P ++ stagePoints b D j) (gapSum (smallCCLen h D)) + D / 16 ≤
      expect μ A (P ++ stagePoints b D (j + 1)) (gapSum (smallCCLen h D)) := by
  set X₀ := P ++ stagePoints b D j
  set X := P ++ stagePoints b D (j + 1)
  have hX₀ : X₀.length ≤ n := he.length_stage_le (by omega)
  have hX : X.length ≤ n := he.length_stage_le hj
  have hD := he.pos
  have hbpos : (0 : ℝ) < b := by exact_mod_cast he.b_pos
  set δ : ℝ := D / (2 * b ^ (j + 1)) with hδdef
  have hδ : 0 < δ := by positivity
  have hXe : X = X₀ ++ newPoints b D j := by
    simp only [X, X₀, stagePoints_succ, List.append_assoc]
  -- the three pointwise facts
  have hpt : ∀ ω,
      gapSum (smallCCLen h D) (A ω X₀) - h * δ * gapSum (smallCCInd h D) (A ω X₀) ≤
        gapSum (smallCCLen h D) (A ω X) - δ * gapSum (smallCCInd h D) (A ω X) := by
    intro ω
    obtain ⟨Z, hZ, hZY, hZc⟩ := (hA.writesOnce ω).exists_perm_append X₀ (newPoints b D j)
      (by rw [← List.length_append, ← hXe]; exact hX)
    rw [← hXe] at hZ
    obtain ⟨hL, -, hLp⟩ := hA.fits ω X hX
    obtain ⟨hL₀, -, -⟩ := hA.fits ω X₀ hX₀
    set old : ℕ × ℝ → Bool := fun e => decide (e.1 ∈ (A ω X₀).map Prod.fst)
    have hfilter : (A ω X).filter old = A ω X₀ :=
      filter_eq_of_perm old hL hL₀ hZ (fun e he => by simpa [old] using hZc e he)
        (fun e he => by simpa [old] using List.mem_map_of_mem (f := Prod.fst) he)
    have hnew : ∀ e ∈ A ω X, old e = false → cur D e = true := by
      intro e he' hold
      have he₀ : e ∉ A ω X₀ := fun h' => by
        simp [old, List.mem_map_of_mem (f := Prod.fst) h'] at hold
      rcases List.mem_append.1 (hZ.subset he') with hz | hz
      · have : e.2 ∈ newPoints b D j := hZY.subset (List.mem_map_of_mem hz)
        exact cur_eq_true.2 (newPoints_bounds he.b_pos hD this).1
      · exact absurd hz he₀
    have hsep := pairwise_sep (D := D) (δ := δ) hLp (fun x hx => he.lt_half hx)
      (stagePoints_spec he.b_pos hD (j + 1)).1
      (fun x hx => (stagePoints_bounds he.b_pos hD hx).1)
      (fun x hx y hy hxy => stagePoints_sep he.b_pos hD hx hy hxy)
    exact stage_pointwise hδ.le old hL hsep hfilter hnew
  have hN₀ : ∀ ω, gapSum (smallCCInd h D) (A ω X₀) ≤ (b : ℝ) ^ j := by
    intro ω
    have h₁ := gapSum_le_countP_sub_one (cur D) (smallCCInd_le (h := h) (D := D)) (A ω X₀)
    rw [countP_cur (hA.fits ω X₀ hX₀).2.2 (fun x hx => he.lt_half hx)
      (fun x hx => (stagePoints_bounds he.b_pos hD hx).1)] at h₁
    have h₂ : (stagePoints b D j).length - 1 ≤ b ^ j := by
      have := length_stagePoints_le he.b_pos hD j
      omega
    calc gapSum (smallCCInd h D) (A ω X₀) ≤ (((stagePoints b D j).length - 1 : ℕ) : ℝ) := h₁
      _ ≤ (b : ℝ) ^ j := by exact_mod_cast h₂
  have hkinds : ∀ ω, (b : ℝ) ^ (j + 1) ≤
      gapSum (smallCCInd h D) (A ω X) + gapSum (largeCCInd h D) (A ω X) +
        gapSum (mixedInd D) (A ω X) := by
    intro ω
    have h₁ := countP_sub_one_le_gapSum (cur D) (cur_le_kinds (h := h) (D := D)) (A ω X)
    rw [gapSum_add, gapSum_add, countP_cur (hA.fits ω X hX).2.2 (fun x hx => he.lt_half hx)
      (fun x hx => (stagePoints_bounds he.b_pos hD hx).1),
      length_stagePoints_succ he.b_pos hD j] at h₁
    push_cast at h₁
    linarith
  -- taking expectations
  have e₁ : expect μ A X₀ (gapSum (smallCCLen h D)) -
      h * δ * expect μ A X₀ (gapSum (smallCCInd h D)) ≤
      expect μ A X (gapSum (smallCCLen h D)) - δ * expect μ A X (gapSum (smallCCInd h D)) := by
    rw [← expect_const_mul, ← expect_const_mul, ← expect_sub hA hX₀, ← expect_sub hA hX]
    exact expect_mono hA hX₀ hX hpt
  have e₂ : expect μ A X₀ (gapSum (smallCCInd h D)) ≤ (b : ℝ) ^ j :=
    expect_le_const hA hX₀ hN₀
  have e₃ : (b : ℝ) ^ (j + 1) ≤ expect μ A X (gapSum (smallCCInd h D)) +
      expect μ A X (gapSum (largeCCInd h D)) + expect μ A X (gapSum (mixedInd D)) := by
    rw [← expect_add hA hX, ← expect_add hA hX]
    exact const_le_expect hA hX hkinds
  have e₄ := expect_mixed_le hA hcomp hc he hj
  -- arithmetic
  have hbj : (0 : ℝ) < (b : ℝ) ^ j := by positivity
  have hb₁ : (b : ℝ) ≤ (b : ℝ) ^ (j + 1) := by
    calc (b : ℝ) = (b : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (b : ℝ) ^ (j + 1) := pow_le_pow_right₀ (by exact_mod_cast he.b_pos) (by omega)
  have a₁ : δ * (b : ℝ) ^ (j + 1) = D / 2 := by
    rw [hδdef]
    field_simp
  have a₂ : h * δ * (b : ℝ) ^ j ≤ D / 8 := by
    have : h * δ * (b : ℝ) ^ j = h * D / (2 * b) := by
      rw [hδdef, pow_succ]
      field_simp
    rw [this, div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (4 * h : ℝ) ≤ b := by exact_mod_cast hh
    nlinarith
  have a₃ : δ * (4 * c) ≤ D / 16 := by
    have : δ * (4 * c) = 2 * c * D / (b : ℝ) ^ (j + 1) := by
      rw [hδdef]
      field_simp
      ring
    rw [this, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have m₂ : h * δ * expect μ A X₀ (gapSum (smallCCInd h D)) ≤ h * δ * (b : ℝ) ^ j :=
    mul_le_mul_of_nonneg_left e₂ (by positivity)
  have m₃ := mul_le_mul_of_nonneg_left e₃ hδ.le
  have m₄ : δ * expect μ A X (gapSum (largeCCInd h D)) ≤ δ * ((b : ℝ) ^ (j + 1) / 2) :=
    mul_le_mul_of_nonneg_left hlarge.le hδ.le
  have m₅ : δ * expect μ A X (gapSum (mixedInd D)) ≤ δ * (4 * c) :=
    mul_le_mul_of_nonneg_left e₄ hδ.le
  rw [mul_add, mul_add] at m₃
  have : δ * ((b : ℝ) ^ (j + 1) / 2) = D / 4 := by rw [mul_div_assoc', a₁]; ring
  linarith

/-- **Every epoch ends.** Some stage `j ∈ [1, k]` has at least `b ^ j / 2` large current-current
gaps in expectation: otherwise, by `expect_stage_step`, the expected total length of the small
current-current gaps after stage `k` would be at least `k D / 16 > c D`, while it is at most the
expected cost, which is at most `c D` (`expect_cost_le`). -/
theorem exists_endStage (hA : IsRandomArrayAlg n M A) (hcomp : Competitive μ A n c)
    (hc : 0 ≤ c) (hb : 32 * c ≤ b) (hh : 4 * h ≤ b) (hk : 16 * c < k)
    (he : EpochStart n k b P D) :
    ∃ j, 1 ≤ j ∧ j ≤ k ∧
      (b ^ j : ℝ) / 2 ≤ expect μ A (P ++ stagePoints b D j) (gapSum (largeCCInd h D)) := by
  by_contra hne
  push Not at hne
  have hD := he.pos
  have grow : ∀ j ≤ k,
      (j : ℝ) * (D / 16) ≤ expect μ A (P ++ stagePoints b D j) (gapSum (smallCCLen h D)) := by
    intro j
    induction j with
    | zero =>
      intro _
      simp only [Nat.cast_zero, zero_mul]
      exact const_le_expect hA (he.length_stage_le (Nat.zero_le _)) fun ω =>
        gapSum_nonneg (List.pairwise_of_forall fun x y => smallCCLen_nonneg x y).isChain
    | succ j ih =>
      intro hj
      have h₁ := ih (by omega)
      have h₂ := expect_stage_step hA hcomp hc hb hh he hj (hne (j + 1) (by omega) hj)
      push_cast
      linarith
  have h₁ := grow k le_rfl
  have h₂ : expect μ A (P ++ stagePoints b D k) (gapSum (smallCCLen h D)) ≤
      expect μ A (P ++ stagePoints b D k) (gapSum gapLen) :=
    expect_mono hA (he.length_stage_le le_rfl) (he.length_stage_le le_rfl) fun ω =>
      gapSum_mono (List.pairwise_of_forall fun x y => smallCCLen_le_gapLen x y).isChain
  have h₃ := expect_cost_le hcomp hc he le_rfl
  have : (k : ℝ) * (D / 16) ≤ c * D := by linarith
  nlinarith

/-- **Step 4: an epoch adds many large gaps.** The epoch ends at a stage `J ∈ [1, k]`, and the
expected number of large gaps grows during the epoch by at least `(b ^ J + 1) / 8`, where
`b ^ J + 1` is the number of requests of the epoch. -/
theorem expect_epoch_step (hA : IsRandomArrayAlg n M A) (hcomp : Competitive μ A n c)
    (hc : 0 ≤ c) (hb : 32 * c ≤ b) (hh : 4 * h ≤ b) (hk : 16 * c < k)
    (he : EpochStart n k b P D) :
    1 ≤ endStage μ A k b h P D ∧ endStage μ A k b h P D ≤ k ∧
      expect μ A P (gapSum (largeInd h)) + ((b : ℝ) ^ endStage μ A k b h P D + 1) / 8 ≤
        expect μ A (P ++ stagePoints b D (endStage μ A k b h P D)) (gapSum (largeInd h)) := by
  obtain ⟨hJ₁, hJk, hJ⟩ := endStage_spec (exists_endStage hA hcomp hc hb hh hk he)
  refine ⟨hJ₁, hJk, ?_⟩
  set J := endStage μ A k b h P D
  set X := P ++ stagePoints b D J
  have hX : X.length ≤ n := he.length_stage_le hJk
  have hP : P.length ≤ n := by
    have := he.length_le
    omega
  have hD := he.pos
  have hpt : ∀ ω, gapSum (largeInd h) (A ω P) ≤
      gapSum (largeInd h) (A ω X) - gapSum (largeCCInd h D) (A ω X) +
        gapSum (mixedInd D) (A ω X) := by
    intro ω
    obtain ⟨Z, hZ, hZY, -⟩ := (hA.writesOnce ω).exists_perm_append P (stagePoints b D J)
      (by rw [← List.length_append]; exact hX)
    obtain ⟨hL, -, -⟩ := hA.fits ω X hX
    obtain ⟨hL₀, -, hL₀p⟩ := hA.fits ω P hP
    refine epoch_pointwise (filter_eq_of_perm _ hL hL₀ hZ ?_ ?_)
    · intro e he'
      have : e.2 ∈ stagePoints b D J := hZY.subset (List.mem_map_of_mem he')
      simpa using cur_eq_true.2 (stagePoints_bounds he.b_pos hD this).1
    · intro e he'
      have : e.2 ∈ P := hL₀p.subset (List.mem_map_of_mem he')
      simpa using cur_eq_false.2 (he.lt_half this)
  have e₁ : expect μ A P (gapSum (largeInd h)) ≤
      expect μ A X (gapSum (largeInd h)) - expect μ A X (gapSum (largeCCInd h D)) +
        expect μ A X (gapSum (mixedInd D)) := by
    rw [← expect_sub hA hX, ← expect_add hA hX]
    exact expect_mono hA hP hX hpt
  have e₂ := expect_mixed_le hA hcomp hc he hJk
  have hbJ : (b : ℝ) ≤ (b : ℝ) ^ J := by
    calc (b : ℝ) = (b : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (b : ℝ) ^ J := pow_le_pow_right₀ (by exact_mod_cast he.b_pos) hJ₁
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast he.b_pos
  linarith

end DeterministicInsertion.LowerBound.ArraySpace
