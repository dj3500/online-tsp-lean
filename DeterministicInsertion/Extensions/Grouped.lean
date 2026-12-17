module

public import DeterministicInsertion.Extensions.Precision
public import DeterministicInsertion.ExitCharges

/-! Preferred slots for several levels of the guide at once. -/

@[expose] public section

open Set
open scoped BigOperators Classical

namespace DeterministicInsertion

variable {V Y : Type*} [PseudoMetricSpace Y]

theorem LevelTree.ancestor_dist_diff (T : LevelTree V Y) {i j : ℤ} {x : V} (h : i ≤ j) (hx : T.At i x) :
    dist (T.point x) (T.point (T.ancestor i j x)) ≤ 3 * (scale j - scale i) := by
  have h' := T.climb_dist hx (j - i).toNat
  rwa [show i + ↑(j - i).toNat = j by omega] at h'

namespace Extension

noncomputable def preferredCount (g : ℕ) : ℕ := ⌈12 * scale (g : ℤ)⌉₊
noncomputable def overflowCount (g : ℕ) : ℕ := ⌈2 * scale (g : ℤ)⌉₊
noncomputable def branchCount (g : ℕ) : ℕ := preferredCount g + overflowCount g

variable (T : LevelTree V Y)

/-- `x ∈ Net_i` and `anc_j(x) = p`; for `i = j - g`, this says that `x` is in the group `B_j(p)`. -/
def InBlock (p : V) (j i : ℤ) (x : V) : Prop :=
  T.At i x ∧ T.ancestor i j x = p

theorem InBlock.dist {T : LevelTree V Y} {p x : V} {i j : ℤ} (hx : InBlock T p j i x) (h : i ≤ j) :
    dist (T.point p) (T.point x) ≤ 3 * (scale j - scale i) := by
  have hd := T.ancestor_dist_diff h hx.1
  rwa [hx.2, dist_comm] at hd

noncomputable def signedDist (p x : V) : ℝ :=
  if T.key x < T.key p then -dist (T.point p) (T.point x) else dist (T.point p) (T.point x)

noncomputable def preferredSlot (g : ℕ) (j : ℤ) (p x : V) : ℕ :=
  ⌊(signedDist T p x + 3 * scale j) / (scale (j - g) / 2)⌋.toNat

theorem signedDist_abs (p x : V) : |signedDist T p x| = dist (T.point p) (T.point x) := by
  unfold signedDist
  split <;> simp [abs_of_nonneg dist_nonneg]

theorem preferredSlot_lt {g : ℕ} {j : ℤ} {p x : V} (hx : InBlock T p j (j - g) x) :
    preferredSlot T g j p x < preferredCount g := by
  have h₀ := hx.dist (show j - (g : ℤ) ≤ j by omega)
  have hr := scale_pos (j - g)
  have hab := signedDist_abs T p x
  have hlt : signedDist T p x + 3 * scale j < (12 * scale g) * (scale (j - g) / 2) := by
    have he : scale (g : ℤ) * scale (j - g) = scale j := by rw [mul_comm, ← scale_add, sub_add_cancel]
    nlinarith only [hr, h₀, hab, le_abs_self (signedDist T p x), he]
  have hc : (0 : ℤ) < (preferredCount g : ℤ) := by
    have hc := Nat.le_ceil (12 * scale (g : ℤ))
    have hp := scale_pos (g : ℤ)
    exact_mod_cast (show (0 : ℝ) < preferredCount g by change _ < (⌈12 * scale (g : ℤ)⌉₊ : ℝ); linarith)
  unfold preferredSlot
  have hf := (div_lt_iff₀ (show 0 < scale (j - g) / 2 by positivity)).mpr hlt
  have hh : (⌊(signedDist T p x + 3 * scale j) / (scale (j - g) / 2)⌋ : ℤ) <
      (preferredCount g : ℤ) := by
    apply Int.floor_lt.mpr
    push_cast
    exact hf.trans_le (Nat.le_ceil _)
  omega

/-- The group `B_j(p)` is ordered: its preferred slots strictly increase in the order of the guide. -/
def BlockOrdered (g : ℕ) (j : ℤ) (p : V) : Prop :=
  ∀ x y, InBlock T p j (j - g) x → InBlock T p j (j - g) y → T.key x < T.key y →
    preferredSlot T g j p x < preferredSlot T g j p y

end Extension

end DeterministicInsertion
