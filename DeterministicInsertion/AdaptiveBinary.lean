module

public import DeterministicInsertion.BitCost
public import Mathlib.Data.Nat.Size

/-! The search bound is read from the new distance row, not provided in advance. -/

@[expose] public section

open Finset
open scoped BigOperators

namespace DeterministicInsertion

def BinaryDistance.width (d : BinaryDistance) : ℕ :=
  max d.num.size d.den.size

theorem BinaryDistance.fits_of_width {d : BinaryDistance} {B : ℕ} (h : d.width ≤ B) (hd : 0 < d.den) :
    d.Fits B := by
  have hn := (le_max_left d.num.size d.den.size).trans h
  have hm := (le_max_right d.num.size d.den.size).trans h
  exact ⟨hd, (Nat.size_le.mp hn).le, (Nat.size_le.mp hm).le⟩

variable {α : Type*}

def rowWidth (d : α → α → BinaryDistance) (x : α) : List (Entry α) → ℕ
  | [] => 0
  | p :: ps => max (d p.point x).width (rowWidth d x ps)

theorem width_le_rowWidth {d : α → α → BinaryDistance} {x : α} {ps : List (Entry α)} {p : Entry α}
    (hp : p ∈ ps) : (d p.point x).width ≤ rowWidth d x ps := by
  induction ps with
  | nil => exact (List.not_mem_nil hp).elim
  | cons q qs ih =>
    rcases List.mem_cons.mp hp with rfl | hp
    · exact le_max_left _ _
    · exact (ih hp).trans (le_max_right _ _)

theorem rowWidth_le {d : α → α → BinaryDistance} {x : α} {ps : List (Entry α)} {B : ℕ}
    (h : ∀ p ∈ ps, (d p.point x).width ≤ B) : rowWidth d x ps ≤ B := by
  induction ps with
  | nil => exact Nat.zero_le _
  | cons p ps ih =>
    exact max_le (h p List.mem_cons_self) (ih (fun q hq => h q (List.mem_cons_of_mem _ hq)))

def adaptiveBinaryStep (d : α → α → BinaryDistance) (previous : Option (State α)) (x : α) :
    Option (Option (State α)) :=
  binaryOnlineStep d (previous.elim 0 (fun s => rowWidth d x s.entries)) previous x

variable [MetricSpace α]

theorem adaptiveBinaryStep_eq (d : α → α → BinaryDistance) (previous : Option (State α)) (x : α)
    (hval : ∀ a b, ((d a b).value : ℝ) = dist a b) (hden : ∀ a b, 0 < (d a b).den) :
    adaptiveBinaryStep d previous x = some (onlineStep previous x) := by
  classical
  apply binaryOnlineStep_eq_local _ _ _ _ hval hden
  intro s hs p hp
  rw [hs]
  exact BinaryDistance.fits_of_width (width_le_rowWidth hp) (hden _ _)

def adaptiveBinaryCore (d : α → α → BinaryDistance) (xs : List α) : Option (Option (State α)) :=
  xs.foldl (fun A x => match A with
    | none => none
    | some A => adaptiveBinaryStep d A x) (some none)

theorem adaptiveBinaryCore_eq (d : α → α → BinaryDistance) (xs : List α)
    (hval : ∀ a b, ((d a b).value : ℝ) = dist a b) (hden : ∀ a b, 0 < (d a b).den) :
    adaptiveBinaryCore d xs = some (onlineCore xs) := by
  induction xs using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs x ih =>
    simp only [adaptiveBinaryCore, onlineCore, List.foldl_append, List.foldl_cons, List.foldl_nil] at ih ⊢
    rw [ih]
    exact adaptiveBinaryStep_eq d _ x hval hden

def adaptiveBinaryTour [DecidableEq α] (d : α → α → BinaryDistance) (xs : List α) :
    Option (List α) :=
  (adaptiveBinaryCore d xs).map fun
    | none => []
    | some s => expand xs s.tour

theorem adaptiveBinaryTour_eq [DecidableEq α] (d : α → α → BinaryDistance) (xs : List α)
    (hval : ∀ a b, ((d a b).value : ℝ) = dist a b) (hden : ∀ a b, 0 < (d a b).den) :
    adaptiveBinaryTour d xs = some (onlineTour xs) := by
  rw [adaptiveBinaryTour, adaptiveBinaryCore_eq d xs hval hden]
  rfl

noncomputable def adaptivePrefixWork (d : α → α → BinaryDistance) (xs : List α) : ℕ :=
  ∑ i : Fin xs.length, (onlineCore (xs.take i)).elim (updateWork 0 0)
    (fun s => updateWork s.entries.length (rowWidth d (xs.get i) s.entries))

theorem adaptive_prefix_work_polynomial (d : α → α → BinaryDistance) (xs : List α) (B : ℕ)
    (hB : ∀ a ∈ xs, ∀ b ∈ xs, (d a b).width ≤ B) :
    adaptivePrefixWork d xs ≤ xs.length * updatePolynomial xs.length B := by
  classical
  have hmono (a b c d : ℕ) (hab : a ≤ b) (hcd : c ≤ d) :
      updatePolynomial a c ≤ updatePolynomial b d := by
    unfold updatePolynomial
    gcongr
  calc
    _ ≤ ∑ _ : Fin xs.length, updatePolynomial xs.length B := by
      refine sum_le_sum fun i _ => ?_
      cases he : onlineCore (xs.take i) with
      | none =>
        exact (updateWork_polynomial 0 0).trans (hmono _ _ _ _ (Nat.zero_le _) (Nat.zero_le _))
      | some s =>
        refine (updateWork_polynomial _ _).trans (hmono _ _ _ _ ?_ ?_)
        · exact (onlineCore_entry_length_le he).trans (by simp [List.length_take])
        · refine rowWidth_le fun p hp => hB _ ?_ _ (List.get_mem _ _)
          exact (List.take_sublist _ _).subset (onlineCore_entry_mem he hp)
    _ = _ := by simp

/-- One constant works for every metric and arrival prefix. The same prefix function
is implemented by exact binary arithmetic with the stated polynomial work bound. -/
theorem deterministic_online_metric_tsp :
    ∃ C : ℝ, 0 < C ∧ ∀ (β : Type*) [MetricSpace β] [DecidableEq β],
      ∃ A : List β → List β,
        (∀ xs x, ∃ l r, A xs = l ++ r ∧ A (xs ++ [x]) = l ++ x :: r) ∧
        (∀ xs, List.Perm (A xs) xs) ∧
        (∀ xs t, List.Perm t xs → listCycleLength (A xs) ≤ C * listCycleLength t) ∧
        (∀ (d : β → β → BinaryDistance) xs,
          (∀ a b, ((d a b).value : ℝ) = dist a b) → (∀ a b, 0 < (d a b).den) →
          adaptiveBinaryTour d xs = some (A xs)) ∧
        (∀ (d : β → β → BinaryDistance) xs B, (∀ a ∈ xs, ∀ b ∈ xs, (d a b).width ≤ B) →
          adaptivePrefixWork d xs ≤ xs.length * updatePolynomial xs.length B) := by
  refine ⟨competitiveConstant, competitiveConstant_pos, fun β _ _ => ?_⟩
  exact ⟨onlineTour, onlineTour_legal, onlineTour_perm, fun _ _ ht => onlineTour_competitive ht,
    adaptiveBinaryTour_eq, adaptive_prefix_work_polynomial⟩

end DeterministicInsertion
