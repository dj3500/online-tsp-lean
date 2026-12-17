module

public import DeterministicInsertion.Competitive

/-!
# The numerical values of the constants

Table `tab:constants` defines the constants of the proof with `ε = 10^{-8}`:

* `C_exc = 3 + 18903/ε` (`exceptionalConstant`, the weight of exceptional sites in
  Theorem `thm:exceptional`),
* `C_src = (5/2) C_exc + 18 + 24 (30 + 8193 C_exc)` (`sourceConstant`, the weight of culprits in
  Lemma `lem:bad-nodes` and Theorem `thm:distinct`),
* `C = 1200 (30 + 10001 C_src) + 1/2` (`competitiveConstant`, the competitive ratio).

The proof of `thm:main` (end of Section `sec:implementation`) states `C_exc < 1.9 · 10^12`,
`C_src < 3.72 · 10^17`, and `C < 4.47 · 10^24`. This file checks that the definitions match
the formulas of the table and computes the exact values:
`C_exc = 1890300000003`, `C_src = 743396390701181283/2`, and
`C = 8921648764083016813611601/2`.
-/

@[expose] public section

namespace DeterministicInsertion

/-- `ε = 10^{-8}` (Table `tab:constants`). -/
theorem ε_eq : ε = 10 ^ (-8 : ℤ) := by
  norm_num [ε]

/-- `C_exc = 3 + 18903/ε`, as in Table `tab:constants`. -/
theorem exceptionalConstant_eq : exceptionalConstant = 3 + 18903 / ε := rfl

/-- `C_src = (5/2) C_exc + 18 + 24 (30 + 8193 C_exc)`, as in Table `tab:constants`. -/
theorem sourceConstant_eq : sourceConstant =
    5 / 2 * exceptionalConstant + 18 + 24 * (30 + 8193 * exceptionalConstant) := by
  rw [sourceConstant, add_assoc]

/-- `C = 1200 (30 + 10001 C_src) + 1/2`, as in Table `tab:constants`. -/
theorem competitiveConstant_eq :
    competitiveConstant = 1200 * (30 + 10001 * sourceConstant) + 1 / 2 := rfl

theorem exceptionalConstant_value : exceptionalConstant = 1890300000003 := by
  norm_num [exceptionalConstant, ε]

theorem sourceConstant_value : sourceConstant = 743396390701181283 / 2 := by
  norm_num [sourceConstant, exceptionalConstant_value]

theorem competitiveConstant_value : competitiveConstant = 8921648764083016813611601 / 2 := by
  norm_num [competitiveConstant, sourceConstant_value]

/-- `C_exc < 1.9 · 10^12` (proof of `thm:main`). -/
theorem exceptionalConstant_lt : exceptionalConstant < 1.9 * 10 ^ 12 := by
  norm_num [exceptionalConstant_value]

/-- `C_src < 3.72 · 10^17` (proof of `thm:main`). -/
theorem sourceConstant_lt : sourceConstant < 3.72 * 10 ^ 17 := by
  norm_num [sourceConstant_value]

/-- `C < 4.47 · 10^24` (Table `tab:constants` and proof of `thm:main`). -/
theorem competitiveConstant_lt : competitiveConstant < 4.47 * 10 ^ 24 := by
  norm_num [competitiveConstant_value]

/-- The bounds are the values rounded up in the last stated digit:
`1.89 · 10^12 < C_exc`, `3.71 · 10^17 < C_src`, and `4.46 · 10^24 < C`. -/
theorem constants_gt : 1.89 * 10 ^ 12 < exceptionalConstant ∧ 3.71 * 10 ^ 17 < sourceConstant ∧
    4.46 * 10 ^ 24 < competitiveConstant := by
  refine ⟨?_, ?_, ?_⟩ <;>
    norm_num [exceptionalConstant_value, sourceConstant_value, competitiveConstant_value]

end DeterministicInsertion
