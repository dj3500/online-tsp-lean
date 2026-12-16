module

public import DeterministicInsertion.Extensions.Disorder
public import DeterministicInsertion.Extensions.Pieces

/-! Overflow and the telescoping comparison between the guide and the array layout. -/

@[expose] public section

open Finset
open scoped BigOperators Classical

namespace DeterministicInsertion.Extension

noncomputable def overflowConstant (g : ℕ) : ℝ := 2 * (disorderConstant g + scale g)

noncomputable def rootCopyBound (g : ℕ) : ℕ :=
  ⌈1 + 3 * overflowConstant g / (2 * overflowCount g)⌉₊

noncomputable def batchConstant (g : ℕ) : ℝ :=
  8 + 6 * (preferredCount g + 2) * (disorderConstant g + overflowConstant g)

variable {V : Type*} [DecidableEq V]

structure CopyBudget (V : Type*) [DecidableEq V] where
  root : V
  internal : Finset V
  leaves : Finset V
  children : V → Finset V
  root_mem : root ∈ internal
  leaves_disjoint : Disjoint internal leaves
  children_disjoint : (↑internal : Set V).PairwiseDisjoint children
  children_union : internal.biUnion children = (internal ∪ leaves).erase root
  radius : V → ℝ
  positive : ∀ v, 0 < radius v
  copies : V → ℕ
  overflow : V → ℕ
  disorder : V → ℕ
  active : ∀ v ∈ internal ∪ leaves, 0 < copies v

namespace CopyBudget

variable (C : CopyBudget V)

noncomputable def overflowWeight : ℝ := ∑ v ∈ C.internal, C.radius v * C.overflow v
noncomputable def disorderWeight : ℝ := ∑ v ∈ C.internal, C.radius v * C.disorder v

theorem overflow_bound (g N : ℕ) {r L : ℝ}
    (hband₀ : C.radius C.root ≤ L) (hband₁ : L < (3 / 2) * C.radius C.root)
    (hscale : ∀ v ∈ C.internal, ∀ w ∈ C.children v, C.radius v = scale g * C.radius w)
    (hleaves : ∀ w ∈ C.leaves, C.radius w = r)
    (hr : 0 ≤ r) (hbottom : N * r ≤ C.radius C.root)
    (hN : ∑ w ∈ C.leaves, C.copies w ≤ N)
    (hD : C.disorderWeight ≤ disorderConstant g * L)
    (hQ : ∀ v ∈ C.internal, (overflowCount g : ℝ) * ((C.copies v : ℝ) - 1) ≤ C.overflow v)
    (he : ∀ v ∈ C.internal, (C.overflow v : ℝ) ≤ C.disorder v +
      ∑ w ∈ C.children v, ((C.copies w : ℝ) - 1)) :
    C.overflowWeight ≤ overflowConstant g * L ∧ C.copies C.root ≤ rootCopyBound g := by
  classical
  let F := scale (g : ℤ)
  let Q : ℝ := overflowCount g
  have hF : 0 < F := scale_pos _
  have hQF : 2 * F ≤ Q := Nat.le_ceil _
  have hQ₀ : 0 < Q := by linarith
  let f := fun w => C.radius w * ((C.copies w : ℝ) - 1)
  have hpos (w : V) (hw : w ∈ C.internal ∪ C.leaves) : 0 ≤ f w :=
    mul_nonneg (C.positive w).le (sub_nonneg.mpr (by exact_mod_cast C.active w hw))
  have hex : C.overflowWeight ≤ C.disorderWeight + F * ∑ w ∈ C.internal ∪ C.leaves, f w := by
    calc
      _ ≤ ∑ v ∈ C.internal, C.radius v *
          (C.disorder v + ∑ w ∈ C.children v, ((C.copies w : ℝ) - 1)) :=
        sum_le_sum fun v hv => mul_le_mul_of_nonneg_left (he v hv) (C.positive v).le
      _ = C.disorderWeight + F * ∑ w ∈ C.internal.biUnion C.children, f w := by
        simp only [mul_add, sum_add_distrib, disorderWeight]
        congr 1
        rw [mul_sum, sum_biUnion C.children_disjoint]
        refine sum_congr rfl fun v hv => ?_
        simp only [mul_sum]
        exact sum_congr rfl fun w hw => by rw [hscale v hv w hw]; unfold f; ring
      _ ≤ _ := by
        rw [C.children_union]
        exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left
          (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun w hw _ => hpos w hw)) hF.le)
  have hin : ∑ w ∈ C.internal, f w ≤ C.overflowWeight / Q := by
    rw [le_div_iff₀ hQ₀, sum_mul]
    exact sum_le_sum fun w hw => by
      have h := mul_le_mul_of_nonneg_left (hQ w hw) (C.positive w).le
      dsimp [f, Q]
      linarith only [h, show
        C.radius w * (overflowCount g * ((C.copies w : ℝ) - 1)) =
          C.radius w * ((C.copies w : ℝ) - 1) * overflowCount g by ring]
  have hl : ∑ w ∈ C.leaves, f w ≤ r * N := by
    rw [mul_sum] at *
    have h₀ : ∑ w ∈ C.leaves, f w ≤ ∑ w ∈ C.leaves, r * (C.copies w : ℝ) := by
      refine sum_le_sum fun w hw => ?_
      dsimp [f]
      rw [hleaves w hw]
      gcongr
      linarith
    rw [← mul_sum] at h₀
    exact h₀.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hN) hr)
  rw [sum_union C.leaves_disjoint] at hex
  have hE₀ : 0 ≤ C.overflowWeight := sum_nonneg fun v _ => mul_nonneg (C.positive v).le (Nat.cast_nonneg _)
  have hhalf : F * (C.overflowWeight / Q) ≤ C.overflowWeight / 2 := by
    have h := mul_le_mul_of_nonneg_right hQF (div_nonneg hE₀ hQ₀.le)
    have he : Q * (C.overflowWeight / Q) = C.overflowWeight := by field_simp
    rw [he] at h
    linarith only [h, show 2 * F * (C.overflowWeight / Q) = 2 * (F * (C.overflowWeight / Q)) by ring]
  have hc : C.overflowWeight ≤ overflowConstant g * L := by
    have h := hex.trans (add_le_add hD (mul_le_mul_of_nonneg_left (add_le_add hin hl) hF.le))
    have hr' := mul_le_mul_of_nonneg_left (hbottom.trans hband₀) hF.le
    rw [mul_comm (N : ℝ)] at hr'
    unfold overflowConstant
    change _ ≤ 2 * (disorderConstant g + F) * L
    nlinarith only [h, hhalf, hr']
  refine ⟨hc, ?_⟩
  have hup : C.radius C.root * C.overflow C.root ≤ C.overflowWeight :=
    single_le_sum (fun v _ => mul_nonneg (C.positive v).le (Nat.cast_nonneg _)) C.root_mem
  have hlhs := mul_le_mul_of_nonneg_left (hQ C.root C.root_mem) (C.positive C.root).le
  have hco : 0 ≤ overflowConstant g := by
    have hcd : 0 ≤ disorderConstant g := by
      unfold disorderConstant badConstant exceptionalConstant
      positivity [hF, ε_pos, chartConstant_pos 0]
    unfold overflowConstant
    linarith
  have hx := (hlhs.trans (hup.trans hc)).trans (mul_le_mul_of_nonneg_left hband₁.le hco)
  have hcancel : Q * ((C.copies C.root : ℝ) - 1) ≤ (3 / 2) * overflowConstant g := by
    apply (mul_le_mul_iff_right₀ (C.positive C.root)).mp
    nlinarith only [hx]
  have hreal : (C.copies C.root : ℝ) ≤ 1 + 3 * overflowConstant g / (2 * Q) := by
    have hv : (C.copies C.root : ℝ) - 1 ≤ 3 * overflowConstant g / (2 * Q) := by
      refine (le_div_iff₀ (by positivity)).mpr ?_
      nlinarith only [hcancel]
    linarith
  have := hreal.trans (Nat.le_ceil _)
  exact_mod_cast this

theorem telescope_cost (charge diff : V → ℝ)
    (hzero : ∀ v ∈ C.leaves, diff v = 0)
    (hstep : ∀ v ∈ C.internal, diff v ≤ (∑ w ∈ C.children v, diff w) + charge v) :
    diff C.root ≤ ∑ v ∈ C.internal, charge v := by
  classical
  have h := sum_le_sum hstep
  rw [sum_add_distrib, ← sum_biUnion C.children_disjoint, C.children_union] at h
  have he := sum_erase_add (s := C.internal ∪ C.leaves) (f := diff)
    (mem_union.mpr (Or.inl C.root_mem))
  rw [sum_union C.leaves_disjoint, sum_eq_zero hzero, add_zero] at he
  linarith

end CopyBudget

end DeterministicInsertion.Extension
