module

public import DeterministicInsertion.LowerBound.ArraySpace.Algorithms

/-!
# The input of the adversary

The input consists of *epochs* `i = 1, 2, …`. For the horizon `n`, the epoch `i` has the *scale*
`D = 4 ^ (i - n - 1)` (`epochScale`), and its points lie in `[D / 2, D]`, so the points of the
earlier epochs are at most `D / 4`. Hence the requests of the first `i` epochs are distinct
(`nodup_epochInput`) and positive (`epochInput_bounds`). The epochs `i ≤ n` have scales less
than `1` (`epochScale_lt_one`); since every epoch has at least one request, the proof only uses
such epochs, so all the requests it uses lie in `(0, 1)`.

For a parameter `b ≥ 1`, an epoch consists of *stages* `j = 1, 2, …`: the *grid* `grid b D j`
consists of the `b ^ j + 1` equally spaced points `D / 2 + D l / (2 b ^ j)`, `l = 0, …, b ^ j`,
of `[D / 2, D]`, these grids are nested (`grid_subset`), and stage `j` presents, in increasing
order, the points of `grid b D j` that were not presented in the earlier stages of the epoch. So
after the stages `1, …, j` the epoch has presented exactly the points of the grid
(`stagePoints_perm_grid`), which are distinct and at distance at least `D / (2 b ^ j)` from each
other (`stagePoints_sep`).

A pair `(cell, point)` of the array is *current* for the epoch at the scale `D` if its point is
at least `D / 2` (`cur`), that is, if its point belongs to the epoch. A gap is
*current-current* if both endpoints are current, and *mixed* if exactly one endpoint is current.

The adversary decides when an epoch ends. For the parameters `k` (the maximal number of stages)
and `h` (the threshold between small and large gaps), the epoch ends after the first stage `j`
at which the expected number of large current-current gaps is at least `b ^ j / 2`
(`endStage`); if there is no such stage among `1, …, k`, it ends after stage `k`. These decisions
depend on the law of the randomized algorithm, through expected values, but not on the outcome
`ω`, so the input `epochInput μ A n k b h i` of the first `i` epochs is fixed in advance.
-/

@[expose] public section

open MeasureTheory

namespace DeterministicInsertion.LowerBound.ArraySpace

/-! ### Grids -/

/-- The grid of the `b ^ j + 1` equally spaced points `D / 2 + D l / (2 b ^ j)`, for
`l = 0, …, b ^ j`, of the interval `[D / 2, D]`. -/
noncomputable def grid (b : ℕ) (D : ℝ) (j : ℕ) : List ℝ :=
  (List.range (b ^ j + 1)).map fun l : ℕ => D / 2 + D * l / (2 * b ^ j)

variable {b : ℕ} {D x y : ℝ} {j : ℕ}

/-- The points of the grid of stage `j` are `D / 2 + D l / (2 b ^ j)` for `l ≤ b ^ j`. -/
theorem mem_grid : x ∈ grid b D j ↔ ∃ l ≤ b ^ j, D / 2 + D * l / (2 * b ^ j) = x := by
  simp [grid]

/-- The grid of stage `j` has `b ^ j + 1` points. -/
theorem length_grid : (grid b D j).length = b ^ j + 1 := by
  simp [grid]

/-- The points of a grid are distinct. -/
theorem nodup_grid (hb : 0 < b) (hD : 0 < D) : (grid b D j).Nodup := by
  have hinj : Function.Injective fun l : ℕ => D / 2 + D * l / (2 * b ^ j) := by
    intro l l' h
    have hbj : (0 : ℝ) < 2 * b ^ j := by positivity
    have h' : D * l = D * l' := by
      simpa [div_left_inj' hbj.ne'] using h
    exact_mod_cast mul_left_cancel₀ hD.ne' h'
  exact List.nodup_range.map hinj

/-- The grids are nested: the point with index `l` of the grid of stage `j` is the point with
index `b l` of the grid of stage `j + 1`. -/
theorem grid_subset (hb : 0 < b) (hx : x ∈ grid b D j) : x ∈ grid b D (j + 1) := by
  rw [mem_grid] at hx ⊢
  obtain ⟨l, hl, rfl⟩ := hx
  refine ⟨b * l, ?_, ?_⟩
  · rw [pow_succ, mul_comm (b ^ j)]
    exact Nat.mul_le_mul_left b hl
  · have : (0 : ℝ) < b := by exact_mod_cast hb
    push_cast
    field_simp
    ring

/-- The points of a grid lie in `[D / 2, D]`. -/
theorem grid_bounds (hb : 0 < b) (hD : 0 < D) (hx : x ∈ grid b D j) : D / 2 ≤ x ∧ x ≤ D := by
  rw [mem_grid] at hx
  obtain ⟨l, hl, rfl⟩ := hx
  have hbj : (0 : ℝ) < b ^ j := by positivity
  have hl' : (l : ℝ) ≤ b ^ j := by exact_mod_cast hl
  constructor
  · have : 0 ≤ D * l / (2 * b ^ j) := by positivity
    linarith
  · have : D * l / (2 * b ^ j) ≤ D / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith

/-- Distinct points of the grid of stage `j` are at distance at least `D / (2 b ^ j)`. -/
theorem grid_sep (hb : 0 < b) (hD : 0 < D) (hx : x ∈ grid b D j) (hy : y ∈ grid b D j)
    (hxy : x ≠ y) : D / (2 * b ^ j) ≤ |x - y| := by
  rw [mem_grid] at hx hy
  obtain ⟨l, _, rfl⟩ := hx
  obtain ⟨l', _, rfl⟩ := hy
  have hll' : l ≠ l' := by
    rintro rfl
    exact hxy rfl
  have e : D / 2 + D * l / (2 * b ^ j) - (D / 2 + D * l' / (2 * b ^ j)) =
      D / (2 * b ^ j) * ((l : ℝ) - l') := by ring
  have hpos : 0 < D / (2 * b ^ j) := by positivity
  have h₁ : 1 ≤ |(l : ℝ) - l'| := by
    rcases Nat.lt_or_gt_of_ne hll' with h | h
    · have : (l : ℝ) + 1 ≤ l' := by exact_mod_cast h
      rw [le_abs]
      right
      linarith
    · have : (l' : ℝ) + 1 ≤ l := by exact_mod_cast h
      rw [le_abs]
      left
      linarith
  rw [e, abs_mul, abs_of_pos hpos]
  nlinarith

/-! ### Stages of an epoch -/

/-- The points presented in the first `j` stages of an epoch at the scale `D`. Stage `j + 1`
presents, in increasing order, the points of `grid b D (j + 1)` that were not presented in the
first `j` stages (`newPoints`). -/
noncomputable def stagePoints (b : ℕ) (D : ℝ) : ℕ → List ℝ
  | 0 => []
  | j + 1 => stagePoints b D j ++
      (grid b D (j + 1)).filter fun x => decide (x ∉ stagePoints b D j)

/-- The points presented in stage `j + 1` of an epoch at the scale `D`. -/
noncomputable def newPoints (b : ℕ) (D : ℝ) (j : ℕ) : List ℝ :=
  (grid b D (j + 1)).filter fun x => decide (x ∉ stagePoints b D j)

@[simp] theorem stagePoints_zero : stagePoints b D 0 = [] := rfl

theorem stagePoints_succ (j : ℕ) :
    stagePoints b D (j + 1) = stagePoints b D j ++ newPoints b D j := rfl

/-- The points of the first `j` stages are distinct points of the grid of stage `j`. -/
theorem stagePoints_spec (hb : 0 < b) (hD : 0 < D) :
    ∀ j, (stagePoints b D j).Nodup ∧ ∀ x ∈ stagePoints b D j, x ∈ grid b D j
  | 0 => ⟨List.nodup_nil, by simp⟩
  | j + 1 => by
    obtain ⟨hn, hs⟩ := stagePoints_spec hb hD j
    rw [stagePoints_succ]
    refine ⟨List.nodup_append.2 ⟨hn, (nodup_grid hb hD).filter _, ?_⟩, ?_⟩
    · intro x hx y hy hxy
      subst hxy
      simp [newPoints, hx] at hy
    · intro x hx
      rcases List.mem_append.1 hx with hx | hx
      · exact grid_subset hb (hs x hx)
      · exact (List.mem_filter.1 hx).1

/-- After the stage `j + 1`, every point of its grid has been presented. -/
theorem grid_subset_stagePoints (j : ℕ) (hx : x ∈ grid b D (j + 1)) :
    x ∈ stagePoints b D (j + 1) := by
  rw [stagePoints_succ]
  by_cases h : x ∈ stagePoints b D j
  · exact List.mem_append_left _ h
  · exact List.mem_append_right _ (List.mem_filter.2 ⟨hx, by simpa using h⟩)

/-- After the stages `1, …, j + 1`, the epoch has presented exactly the points of the grid of
stage `j + 1`, each once. -/
theorem stagePoints_perm_grid (hb : 0 < b) (hD : 0 < D) (j : ℕ) :
    (stagePoints b D (j + 1)).Perm (grid b D (j + 1)) :=
  (List.perm_ext_iff_of_nodup (stagePoints_spec hb hD (j + 1)).1 (nodup_grid hb hD)).2 fun _ =>
    ⟨(stagePoints_spec hb hD (j + 1)).2 _, grid_subset_stagePoints j⟩

/-- The stages `1, …, j + 1` of an epoch present `b ^ (j + 1) + 1` requests. -/
theorem length_stagePoints_succ (hb : 0 < b) (hD : 0 < D) (j : ℕ) :
    (stagePoints b D (j + 1)).length = b ^ (j + 1) + 1 := by
  rw [(stagePoints_perm_grid hb hD j).length_eq, length_grid]

/-- The stages `1, …, j` of an epoch present at most `b ^ j + 1` requests. -/
theorem length_stagePoints_le (hb : 0 < b) (hD : 0 < D) (j : ℕ) :
    (stagePoints b D j).length ≤ b ^ j + 1 := by
  cases j with
  | zero => simp
  | succ j => rw [length_stagePoints_succ hb hD j]

/-- The requests of an epoch at the scale `D` lie in `[D / 2, D]`. -/
theorem stagePoints_bounds (hb : 0 < b) (hD : 0 < D) (hx : x ∈ stagePoints b D j) :
    D / 2 ≤ x ∧ x ≤ D :=
  grid_bounds hb hD ((stagePoints_spec hb hD j).2 x hx)

/-- The requests of a stage of an epoch at the scale `D` lie in `[D / 2, D]`. -/
theorem newPoints_bounds (hb : 0 < b) (hD : 0 < D) (hx : x ∈ newPoints b D j) :
    D / 2 ≤ x ∧ x ≤ D :=
  grid_bounds hb hD (List.mem_filter.1 hx).1

/-- Distinct points of the first `j` stages are at distance at least `D / (2 b ^ j)`. -/
theorem stagePoints_sep (hb : 0 < b) (hD : 0 < D) (hx : x ∈ stagePoints b D j)
    (hy : y ∈ stagePoints b D j) (hxy : x ≠ y) : D / (2 * b ^ j) ≤ |x - y| :=
  grid_sep hb hD ((stagePoints_spec hb hD j).2 x hx) ((stagePoints_spec hb hD j).2 y hy) hxy

/-! ### Kinds of gaps -/

/-- A pair `(cell, point)` of the array is *current* for the epoch at the scale `D` if its point
is at least `D / 2`. -/
noncomputable def cur (D : ℝ) (e : ℕ × ℝ) : Bool := decide (D / 2 ≤ e.2)

/-- The indicator of a *large current-current* gap: both endpoints are current, and at least `h`
empty cells lie between them. -/
noncomputable def largeCCInd (h : ℕ) (D : ℝ) (x y : ℕ × ℝ) : ℝ :=
  if cur D x = true ∧ cur D y = true ∧ x.1 + h < y.1 then 1 else 0

/-! ### The input -/

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **The end of an epoch.** For the epoch at the scale `D` that starts after the input `P`, the
first stage `j ∈ [1, k]` after which the expected number of large current-current gaps is at
least `b ^ j / 2`; and `k` if there is no such stage. -/
noncomputable def endStage (μ : Measure Ω) (A : Ω → List ℝ → List (ℕ × ℝ)) (k b h : ℕ)
    (P : List ℝ) (D : ℝ) : ℕ := by
  classical
  exact if hex : ∃ j, 1 ≤ j ∧ j ≤ k ∧
      (b ^ j : ℝ) / 2 ≤ expect μ A (P ++ stagePoints b D j) (gapSum (largeCCInd h D))
    then Nat.find hex else k

/-- The scale `D_i = 4 ^ (i - n - 1)` of the epoch `i`, for the horizon `n`. -/
noncomputable def epochScale (n i : ℕ) : ℝ := 4 ^ i / 4 ^ (n + 1)

theorem epochScale_pos (n i : ℕ) : 0 < epochScale n i := by
  unfold epochScale
  positivity

/-- The scales grow by a factor of `4` from one epoch to the next. -/
theorem epochScale_succ (n i : ℕ) : epochScale n (i + 1) = 4 * epochScale n i := by
  unfold epochScale
  rw [pow_succ]
  ring

/-- The epochs `i ≤ n` have scales less than `1`. -/
theorem epochScale_lt_one {n i : ℕ} (hi : i ≤ n) : epochScale n i < 1 := by
  unfold epochScale
  rw [div_lt_one (by positivity)]
  exact pow_lt_pow_right₀ (by norm_num) (by omega)

/-- **The input of the adversary** for the horizon `n`: the requests of the first `i` epochs. The
epoch `i + 1` has the scale `epochScale n (i + 1) = 4 ^ (i - n)`, and it presents the points of
its stages `1, …, endStage`. -/
noncomputable def epochInput (μ : Measure Ω) (A : Ω → List ℝ → List (ℕ × ℝ)) (n k b h : ℕ) :
    ℕ → List ℝ
  | 0 => []
  | i + 1 => epochInput μ A n k b h i ++ stagePoints b (epochScale n (i + 1))
      (endStage μ A k b h (epochInput μ A n k b h i) (epochScale n (i + 1)))

variable {μ : Measure Ω} {A : Ω → List ℝ → List (ℕ × ℝ)} {n k h : ℕ} {P : List ℝ}

/-- If some stage `j ∈ [1, k]` has at least `b ^ j / 2` large current-current gaps in
expectation, then the epoch ends at such a stage. -/
theorem endStage_spec
    (hex : ∃ j, 1 ≤ j ∧ j ≤ k ∧
      (b ^ j : ℝ) / 2 ≤ expect μ A (P ++ stagePoints b D j) (gapSum (largeCCInd h D))) :
    1 ≤ endStage μ A k b h P D ∧ endStage μ A k b h P D ≤ k ∧
      (b ^ endStage μ A k b h P D : ℝ) / 2 ≤
        expect μ A (P ++ stagePoints b D (endStage μ A k b h P D)) (gapSum (largeCCInd h D)) := by
  classical
  unfold endStage
  rw [dite_eq_left hex]
  exact Nat.find_spec hex

/-- Every epoch has at least one stage. -/
theorem one_le_endStage (hk : 1 ≤ k) : 1 ≤ endStage μ A k b h P D := by
  classical
  unfold endStage
  split_ifs with hex
  · exact (Nat.find_spec hex).1
  · exact hk

/-- Every epoch has at most `k` stages. -/
theorem endStage_le : endStage μ A k b h P D ≤ k := by
  classical
  unfold endStage
  split_ifs with hex
  · exact (Nat.find_spec hex).2.1
  · exact le_rfl

theorem epochInput_succ (i : ℕ) :
    epochInput μ A n k b h (i + 1) = epochInput μ A n k b h i ++
      stagePoints b (epochScale n (i + 1))
        (endStage μ A k b h (epochInput μ A n k b h i) (epochScale n (i + 1))) := rfl

/-- The requests of the first `i` epochs lie in `(0, epochScale n i]`. -/
theorem epochInput_bounds (hb : 0 < b) :
    ∀ i, ∀ x ∈ epochInput μ A n k b h i, 0 < x ∧ x ≤ epochScale n i
  | 0 => by simp [epochInput]
  | i + 1 => by
    intro x hx
    rw [epochInput_succ] at hx
    have hpos := epochScale_pos n i
    rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨h₀, h₁⟩ := epochInput_bounds hb i x hx
      exact ⟨h₀, by rw [epochScale_succ]; linarith⟩
    · obtain ⟨h₀, h₁⟩ := stagePoints_bounds hb (epochScale_pos n (i + 1)) hx
      exact ⟨by linarith [epochScale_pos n (i + 1)], h₁⟩

/-- The requests of the first `i` epochs are distinct: the requests of each epoch are distinct,
and larger than the requests of the earlier epochs. -/
theorem nodup_epochInput (hb : 0 < b) : ∀ i, (epochInput μ A n k b h i).Nodup
  | 0 => List.nodup_nil
  | i + 1 => by
    rw [epochInput_succ]
    refine List.nodup_append.2 ⟨nodup_epochInput hb i,
      (stagePoints_spec hb (epochScale_pos n (i + 1)) _).1, ?_⟩
    intro x hx y hy hxy
    subst hxy
    have h₁ := (epochInput_bounds hb i x hx).2
    have h₂ := (stagePoints_bounds hb (epochScale_pos n (i + 1)) hy).1
    rw [epochScale_succ] at h₂
    linarith [epochScale_pos n i]

/-- Every epoch presents at least one request, so the first `i` epochs present at least `i`. -/
theorem le_length_epochInput (hb : 0 < b) (hk : 1 ≤ k) :
    ∀ i, i ≤ (epochInput μ A n k b h i).length
  | 0 => Nat.zero_le _
  | i + 1 => by
    rw [epochInput_succ, List.length_append]
    have ih := le_length_epochInput hb hk i
    obtain ⟨j, hj⟩ : ∃ j, endStage μ A k b h (epochInput μ A n k b h i) (epochScale n (i + 1)) =
        j + 1 := Nat.exists_eq_add_one_of_ne_zero (by
          have := one_le_endStage (μ := μ) (A := A) (b := b) (h := h)
            (P := epochInput μ A n k b h i) (D := epochScale n (i + 1)) hk
          omega)
    rw [hj, length_stagePoints_succ hb (epochScale_pos n (i + 1))]
    omega

end DeterministicInsertion.LowerBound.ArraySpace
