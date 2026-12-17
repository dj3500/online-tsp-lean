module

public import DeterministicInsertion.LowerBound.ArraySpace.Gaps
public import Mathlib.Data.Set.Finite.List
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# Randomized online algorithms in the array model

We consider the array model of online metric TSP on the real line, for the horizon `n`: the
requests are reals, and after the requests `xs` have arrived, a deterministic online algorithm
holds them in an array, written as the list `A xs` of pairs `(cell, point)`, in increasing order
of the cells.

* `WritesOnce n A`: one irrevocable write per arrival. While fewer than `n` requests have
  arrived, the arrival of `x` adds one pair `(k, x)` with a cell `k` that was empty.
* `FitsArray n M A`: after at most `n` arrivals, the pairs are listed in strictly increasing order
  of their cells, all cells are below `M`, and the array holds every request once.
* `IsRandomArrayAlg n M A`: a randomized algorithm, i.e. a deterministic algorithm `A ω` with
  these properties for every outcome `ω` of a probability space, whose array contents are a
  discrete random variable: the sets `{ω | A ω xs = L}` are measurable.
* `Competitive μ A n c`: the algorithm is `c`-competitive in expectation on the inputs of at
  most `n - 2` distinct requests in `(0, 1)`.

Facts about deterministic algorithms:

* `WritesOnce.exists_perm_append`: after the further requests `Y`, the array holds the old
  pairs and new pairs `Z`, whose points are the requests of `Y` and whose cells were empty.
* `filter_eq_of_perm`: hence the old pairs form the sublist of the new array obtained by
  filtering by any predicate that holds on the old pairs and fails on the new ones.
* `mul_gapSum_largeInd_le`: if all cells are below `M`, then `h` times the number of *large*
  gaps (gaps with at least `h` empty cells between their endpoints) is at most `M`.

Facts about randomized algorithms (`IsRandomArrayAlg`): for a fixed input of length at most `n`,
the array contents take finitely many values (`finite_range`). So every function `f` of the
array contents is integrable (`integrable_comp`), and the *expected value*
`expect μ A X f = ∫ ω, f (A ω X) ∂μ` is linear and monotone (`expect_add`, `expect_sub`,
`expect_const_mul`, `expect_const`, `expect_mono`).
-/

@[expose] public section

open MeasureTheory

namespace DeterministicInsertion.LowerBound.ArraySpace

/-! ### Deterministic online algorithms in the array model -/

/-- **One irrevocable write per arrival**, for the horizon `n`: while fewer than `n` requests
have arrived, the arrival of a request `x` adds exactly one pair `(k, x)` to the contents of the
array, for a cell `k` that was empty, and keeps all the other pairs. -/
def WritesOnce (n : ℕ) (A : List ℝ → List (ℕ × ℝ)) : Prop :=
  ∀ (xs : List ℝ) (x : ℝ), xs.length < n →
    ∃ k : ℕ, k ∉ (A xs).map Prod.fst ∧ (A (xs ++ [x])).Perm ((k, x) :: A xs)

/-- **An array of cells below `M` holding every request once**, for the horizon `n`: after at
most `n` arrivals, the pairs `(cell, point)` are listed in strictly increasing order of their
cells, every cell is below `M`, and the points are the requests received. -/
def FitsArray (n : ℕ) (M : ℝ) (A : List ℝ → List (ℕ × ℝ)) : Prop :=
  ∀ xs : List ℝ, xs.length ≤ n →
    (A xs).Pairwise (fun a b => a.1 < b.1) ∧ (∀ a ∈ A xs, (a.1 : ℝ) < M) ∧
      ((A xs).map Prod.snd).Perm xs

/-- **Iterated writes.** After the further requests `Y`, the array holds the old pairs `A X` and
new pairs `Z`, whose points are the requests of `Y` and whose cells are not cells of `A X`. -/
theorem WritesOnce.exists_perm_append {n : ℕ} {A : List ℝ → List (ℕ × ℝ)}
    (hA : WritesOnce n A) (X Y : List ℝ) (hXY : X.length + Y.length ≤ n) :
    ∃ Z : List (ℕ × ℝ), (A (X ++ Y)).Perm (Z ++ A X) ∧ (Z.map Prod.snd).Perm Y ∧
      ∀ e ∈ Z, e.1 ∉ (A X).map Prod.fst := by
  induction Y using List.reverseRecOn with
  | nil => exact ⟨[], by simp, by simp, by simp⟩
  | append_singleton Y y ih =>
    simp only [List.length_append, List.length_singleton] at hXY
    obtain ⟨Z, hZ, hZY, hZc⟩ := ih (by omega)
    obtain ⟨k, hk, hperm⟩ := hA (X ++ Y) y (by simp only [List.length_append]; omega)
    refine ⟨(k, y) :: Z, ?_, ?_, ?_⟩
    · rw [← List.append_assoc]
      exact hperm.trans (List.Perm.cons _ hZ)
    · simp only [List.map_cons]
      exact (List.Perm.cons y hZY).trans (List.perm_append_singleton y Y).symm
    · intro e he
      rcases List.mem_cons.1 he with rfl | he
      · intro hmem
        apply hk
        obtain ⟨e', he', hee'⟩ := List.mem_map.1 hmem
        exact List.mem_map.2 ⟨e', hZ.symm.subset (List.mem_append_right _ he'), hee'⟩
      · exact hZc e he

/-- **The old pairs form a sublist.** If the array `L` is a permutation of `Z ++ L₀`, both `L` and
`L₀` are listed in increasing order of their cells, and the predicate `old` holds on the pairs of
`L₀` and fails on the pairs of `Z`, then filtering `L` by `old` gives `L₀`. -/
theorem filter_eq_of_perm {L L₀ Z : List (ℕ × ℝ)} (old : ℕ × ℝ → Bool)
    (hL : L.Pairwise fun a b => a.1 < b.1) (hL₀ : L₀.Pairwise fun a b => a.1 < b.1)
    (hp : L.Perm (Z ++ L₀)) (hZ : ∀ e ∈ Z, old e = false) (h₀ : ∀ e ∈ L₀, old e = true) :
    L.filter old = L₀ := by
  have h₁ : (L.filter old).Perm L₀ := by
    have := hp.filter old
    have hZ' : Z.filter old = [] := List.filter_eq_nil_iff.2 fun e he => by simp [hZ e he]
    have h₀' : L₀.filter old = L₀ := List.filter_eq_self.2 h₀
    rwa [List.filter_append, hZ', h₀', List.nil_append] at this
  exact List.Perm.eq_of_pairwise (fun a b _ _ hab hba => absurd (hab.trans hba) (lt_irrefl _))
    (hL.filter old) hL₀ h₁

/-! ### Large gaps -/

/-- The indicator of a *large* gap `(x, y)`: at least `h` empty cells lie between the cells of `x`
and `y`, that is, `x.1 + h < y.1`. The other gaps are *small*. -/
noncomputable def largeInd (h : ℕ) (x y : ℕ × ℝ) : ℝ := if x.1 + h < y.1 then 1 else 0

/-- The indicator of a large gap is nonnegative. -/
theorem largeInd_nonneg (h : ℕ) (x y : ℕ × ℝ) : 0 ≤ largeInd h x y := by
  unfold largeInd; split <;> norm_num

/-- The induction behind `mul_gapSum_largeInd_le`: for an array starting with the pair `a`,
`h` times the number of large gaps plus the cell of `a` is at most `M`. -/
theorem mul_gapSum_largeInd_le_aux (h : ℕ) {M : ℝ} :
    ∀ (L : List (ℕ × ℝ)) (a : ℕ × ℝ), (a :: L).Pairwise (fun x y => x.1 < y.1) →
      (∀ e ∈ a :: L, (e.1 : ℝ) < M) → h * gapSum (largeInd h) (a :: L) + a.1 ≤ M
  | [], a, _, hM => by
    simpa using (hM a List.mem_cons_self).le
  | b :: L, a, hs, hM => by
    simp only [gapSum_cons_cons]
    have ih := mul_gapSum_largeInd_le_aux h L b hs.of_cons
      fun e he => hM e (List.mem_cons_of_mem _ he)
    have hab : a.1 < b.1 := List.rel_of_pairwise_cons hs List.mem_cons_self
    by_cases hl : a.1 + h < b.1
    · have e : largeInd h a b = 1 := ite_eq_left hl
      have : (a.1 : ℝ) + h < b.1 := by exact_mod_cast hl
      rw [e, mul_add, mul_one]
      linarith
    · have e : largeInd h a b = 0 := ite_eq_right hl
      have : (a.1 : ℝ) < b.1 := by exact_mod_cast hab
      rw [e, zero_add]
      linarith

/-- **Large gaps use many cells.** In an array whose cells are below `M ≥ 0`, listed in increasing
order, `h` times the number of large gaps is at most `M`: every large gap spans more than `h`
cells, and the gaps span disjoint ranges of cells. -/
theorem mul_gapSum_largeInd_le (h : ℕ) {M : ℝ} (hM₀ : 0 ≤ M) {L : List (ℕ × ℝ)}
    (hs : L.Pairwise fun x y => x.1 < y.1) (hM : ∀ e ∈ L, (e.1 : ℝ) < M) :
    h * gapSum (largeInd h) L ≤ M := by
  cases L with
  | nil => simpa using hM₀
  | cons a L =>
    have := mul_gapSum_largeInd_le_aux h L a hs hM
    have : (0 : ℝ) ≤ a.1 := Nat.cast_nonneg _
    linarith

/-! ### Randomized online algorithms -/

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A **randomized online algorithm in the array model**, for the horizon `n` and the cells below
`M`: for every outcome `ω`, `A ω` is a deterministic online algorithm with one irrevocable write
per arrival that holds every request once in an array of cells below `M`, and the contents of the
array on every input are a discrete random variable. -/
structure IsRandomArrayAlg (n : ℕ) (M : ℝ) (A : Ω → List ℝ → List (ℕ × ℝ)) : Prop where
  /-- Every `A ω` writes each of the first `n` requests irrevocably into an empty cell. -/
  writesOnce : ∀ ω, WritesOnce n (A ω)
  /-- Every `A ω` holds the requests once each, in increasing order of cells below `M`. -/
  fits : ∀ ω, FitsArray n M (A ω)
  /-- The contents of the array on every input are a discrete random variable. -/
  measurableSet : ∀ (xs : List ℝ) (L : List (ℕ × ℝ)), MeasurableSet {ω | A ω xs = L}

/-- The randomized algorithm `(μ, A)` is **`c`-competitive in expectation** on the inputs of at
most `n - 2` distinct requests in `(0, 1)`: for every such input `X` and every ordering `t` of its
requests, the expected length of the path read from the array is at most `c` times the length of
`t`. (Such inputs leave room for two more requests within the horizon `n`, for instance `0` and
`1`, which are not among their requests.) -/
def Competitive (μ : Measure Ω) (A : Ω → List ℝ → List (ℕ × ℝ)) (n : ℕ) (c : ℝ) : Prop :=
  ∀ X t : List ℝ, X.length + 2 ≤ n → X.Nodup → (∀ x ∈ X, 0 < x ∧ x < 1) → t.Perm X →
    ∫ ω, spaceLinearLength ((A ω X).map Prod.snd) ∂μ ≤ c * spaceLinearLength t

/-- The expected value of a function `f` of the contents of the array after the input `X`. -/
noncomputable def expect (μ : Measure Ω) (A : Ω → List ℝ → List (ℕ × ℝ)) (X : List ℝ)
    (f : List (ℕ × ℝ) → ℝ) : ℝ :=
  ∫ ω, f (A ω X) ∂μ

variable {μ : Measure Ω} {A : Ω → List ℝ → List (ℕ × ℝ)} {n : ℕ} {M : ℝ}

/-- On a fixed input of length at most `n`, the contents of the array take finitely many values:
lists of length `X.length` of pairs whose cells are below `M` and whose points are requests. -/
theorem IsRandomArrayAlg.finite_range (hA : IsRandomArrayAlg n M A) {X : List ℝ}
    (hX : X.length ≤ n) : (Set.range fun ω => A ω X).Finite := by
  classical
  let S : Finset (ℕ × ℝ) := Finset.range ⌈M⌉₊ ×ˢ X.toFinset
  have hfin : (List.map Subtype.val '' {l : List S | l.length = X.length}).Finite :=
    (List.finite_length_eq S X.length).image _
  refine hfin.subset ?_
  rintro _ ⟨ω, rfl⟩
  obtain ⟨_, hcell, hperm⟩ := hA.fits ω X hX
  have hmem : ∀ e ∈ A ω X, e ∈ S := by
    intro e he
    simp only [S, Finset.mem_product, Finset.mem_range, List.mem_toFinset]
    exact ⟨Nat.lt_ceil.2 (hcell e he), hperm.subset (List.mem_map_of_mem he)⟩
  refine ⟨(A ω X).attach.map fun e => ⟨e.1, hmem e.1 e.2⟩, ?_, ?_⟩
  · simp [← hperm.length_eq]
  · rw [List.map_map]
    exact List.attach_map_subtype_val _

/-- Every function of the contents of the array is measurable: its preimages are finite unions of
the measurable sets `{ω | A ω X = L}`. -/
theorem IsRandomArrayAlg.measurable_comp (hA : IsRandomArrayAlg n M A) {X : List ℝ}
    (hX : X.length ≤ n) (f : List (ℕ × ℝ) → ℝ) : Measurable fun ω => f (A ω X) := by
  intro B _
  have : (fun ω => f (A ω X)) ⁻¹' B =
      ⋃ L ∈ (Set.range fun ω => A ω X) ∩ f ⁻¹' B, {ω | A ω X = L} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_range,
      Set.mem_ofPred_eq, exists_prop]
    constructor
    · intro h
      exact ⟨A ω X, ⟨⟨ω, rfl⟩, h⟩, rfl⟩
    · rintro ⟨L, ⟨_, hL⟩, rfl⟩
      exact hL
  rw [this]
  exact MeasurableSet.biUnion ((hA.finite_range hX).subset Set.inter_subset_left).countable
    fun L _ => hA.measurableSet X L

/-- Every function of the contents of the array is integrable: it is measurable and takes
finitely many values. -/
theorem IsRandomArrayAlg.integrable_comp [IsFiniteMeasure μ] (hA : IsRandomArrayAlg n M A)
    {X : List ℝ} (hX : X.length ≤ n) (f : List (ℕ × ℝ) → ℝ) :
    Integrable (fun ω => f (A ω X)) μ := by
  obtain ⟨C, hC⟩ := ((hA.finite_range hX).image fun L => ‖f L‖).bddAbove
  exact Integrable.of_bound (hA.measurable_comp hX f).aestronglyMeasurable C
    (ae_of_all _ fun ω => hC ⟨A ω X, ⟨ω, rfl⟩, rfl⟩)

section Expect

/-! For a probability measure `μ` and inputs of length at most `n`, expectations of functions of
the array are linear and monotone. -/

variable [IsProbabilityMeasure μ] (hA : IsRandomArrayAlg n M A)
include hA

theorem expect_add {X : List ℝ} (hX : X.length ≤ n) (f g : List (ℕ × ℝ) → ℝ) :
    expect μ A X (fun L => f L + g L) = expect μ A X f + expect μ A X g :=
  integral_add (hA.integrable_comp hX f) (hA.integrable_comp hX g)

theorem expect_sub {X : List ℝ} (hX : X.length ≤ n) (f g : List (ℕ × ℝ) → ℝ) :
    expect μ A X (fun L => f L - g L) = expect μ A X f - expect μ A X g :=
  integral_sub (hA.integrable_comp hX f) (hA.integrable_comp hX g)

omit [IsProbabilityMeasure μ] hA in
theorem expect_const_mul (X : List ℝ) (r : ℝ) (f : List (ℕ × ℝ) → ℝ) :
    expect μ A X (fun L => r * f L) = r * expect μ A X f :=
  integral_const_mul r _

omit hA in
theorem expect_const (X : List ℝ) (r : ℝ) : expect μ A X (fun _ => r) = r := by
  simp [expect]

/-- **Monotonicity of expectations**, also between two inputs `X` and `Y`. -/
theorem expect_mono {X Y : List ℝ} (hX : X.length ≤ n) (hY : Y.length ≤ n)
    {f g : List (ℕ × ℝ) → ℝ} (h : ∀ ω, f (A ω X) ≤ g (A ω Y)) :
    expect μ A X f ≤ expect μ A Y g :=
  integral_mono (hA.integrable_comp hX f) (hA.integrable_comp hY g) h

theorem expect_le_const {X : List ℝ} (hX : X.length ≤ n) {f : List (ℕ × ℝ) → ℝ} {r : ℝ}
    (h : ∀ ω, f (A ω X) ≤ r) : expect μ A X f ≤ r := by
  simpa [expect_const] using expect_mono (μ := μ) hA hX hX (g := fun _ => r) h

theorem const_le_expect {X : List ℝ} (hX : X.length ≤ n) {f : List (ℕ × ℝ) → ℝ} {r : ℝ}
    (h : ∀ ω, r ≤ f (A ω X)) : r ≤ expect μ A X f := by
  simpa [expect_const] using expect_mono (μ := μ) hA hX hX (f := fun _ => r) h

end Expect

end DeterministicInsertion.LowerBound.ArraySpace
