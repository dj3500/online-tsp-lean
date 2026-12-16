module

public import DeterministicInsertion.Extensions.Epochs

/-! The length comparison for a batch, separated from the allocation protocol. -/

@[expose] public section

open Finset
open scoped BigOperators Classical

namespace DeterministicInsertion.Extension

variable {Y : Type*} [PseudoMetricSpace Y]

private theorem pathFrom_perturbed (x x' : Y) (l : List (Y × Y)) :
    pathFrom x (l.map Prod.fst) ≤ pathFrom x' (l.map Prod.snd) +
      dist x x' + 2 * (l.map fun q => dist q.1 q.2).sum := by
  induction l generalizing x x' with
  | nil => simp [pathFrom, dist_nonneg]
  | cons p l ih =>
    simp only [List.map_cons, List.sum_cons, pathFrom]
    have ht := dist_triangle4 x x' p.2 p.1
    rw [dist_comm p.2 p.1] at ht
    linarith [ih p.1 p.2]

theorem linearLength_perturbed (l : List (Y × Y)) :
    linearLength (l.map Prod.fst) ≤ linearLength (l.map Prod.snd) +
      2 * (l.map fun q => dist q.1 q.2).sum := by
  cases l with
  | nil => simp [linearLength]
  | cons p l =>
    simp only [List.map_cons, List.sum_cons, linearLength]
    linarith [pathFrom_perturbed p.1 p.2 l, dist_nonneg (x := p.1) (y := p.2)]

theorem linearLength_restore (P : List (Y × Y)) {r : ℝ} (hr : 0 ≤ r)
    {N : ℕ} (hN : P.length ≤ N) (hclose : ∀ q ∈ P, dist q.1 q.2 ≤ 3 * r) :
    linearLength (P.map Prod.fst) ≤ linearLength (P.map Prod.snd) + 6 * N * r := by
  have hsum : (P.map fun q => dist q.1 q.2).sum ≤ P.length * (3 * r) := by
    induction P with
    | nil => simp
    | cons x P ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ]
      have h := ih (by simp at hN; omega) (fun q hq => hclose q (List.mem_cons_of_mem _ hq))
      linarith [hclose x List.mem_cons_self]
  have hcast : (P.length : ℝ) ≤ N := by exact_mod_cast hN
  nlinarith only [linearLength_perturbed P, hsum, mul_le_mul_of_nonneg_right hcast hr]

theorem local_rearrangement {mid fin : Piece Y} {r : ℝ} (hr : 0 ≤ r) (U a e : ℕ)
    (hfix : a + e = 0 → mid = fin)
    (hperm : ∃ (p p' : Piece Y) (l l' : List (Piece Y)), mid = p.join l ∧ fin = p'.join l' ∧
      (p :: l).Perm (p' :: l') ∧ (p :: l).length ≤ U + e)
    (hdiam : ∀ x ∈ mid.word, ∀ y ∈ mid.word, dist x y ≤ 6 * r) :
    Piece.Δ mid fin ≤ 6 * (U + 2 : ℝ) * r * (a + e) := by
  by_cases h : a + e = 0
  · rw [← hfix h, Piece.delta_refl]
    positivity
  · obtain ⟨p,p',l,l',rfl,rfl,hp,hn⟩ := hperm
    have he := Piece.delta_permute p p' l l' hp hdiam
    have hn' : (((p :: l).length + 1 : ℕ) : ℝ) ≤ (U + 2 : ℝ) * (a + e) := by
      have hcast : ((p :: l).length : ℝ) ≤ (U : ℝ) + e := by exact_mod_cast hn
      have h₀ : (1 : ℝ) ≤ (a : ℝ) + e := by exact_mod_cast (show 1 ≤ a + e by omega)
      have h₁ := mul_le_mul_of_nonneg_left h₀ (Nat.cast_nonneg (α := ℝ) U)
      push_cast
      nlinarith only [hcast, h₀, h₁, Nat.cast_nonneg (α := ℝ) a]
    exact he.trans ((mul_le_mul_of_nonneg_right hn' (by positivity)).trans_eq (by ring))

variable {V : Type*} [DecidableEq V]

theorem batch_representative_cost (C : CopyBudget V) (U : ℕ)
    (guide actual : V → Piece Y)
    (hLeaf : ∀ v ∈ C.leaves, guide v = actual v)
    (hChildren : ∀ v ∈ C.internal, ∃ (x : V) (l : List V) (mid : Piece Y),
      (x :: l).Nodup ∧ (x :: l).toFinset = C.children v ∧
        guide v = (guide x).join (l.map guide) ∧ mid = (actual x).join (l.map actual) ∧
        Piece.Δ mid (actual v) ≤ 6 * (U + 2 : ℝ) * C.radius v * (C.disorder v + C.overflow v)) :
    (actual C.root).length - (guide C.root).length ≤
      6 * (U + 2 : ℝ) * (C.disorderWeight + C.overflowWeight) := by
  let diff := fun v => Piece.Δ (guide v) (actual v)
  let χ := fun v => 6 * (U + 2 : ℝ) * C.radius v * (C.disorder v + C.overflow v)
  have hzero (v : V) (hv : v ∈ C.leaves) : diff v = 0 := by
    dsimp [diff]
    rw [← hLeaf v hv]
    exact Piece.delta_refl _
  have hstep (v : V) (hv : v ∈ C.internal) :
      diff v ≤ (∑ w ∈ C.children v, diff w) + χ v := by
    obtain ⟨x, l, mid, hn, hl, h₀, h₁, h₂⟩ := hChildren v hv
    have h₃ := Piece.delta_join (guide x) (actual x) (l.map fun w => (guide w, actual w))
    simp only [List.map_map, Function.comp_def] at h₃
    have hs : diff x + (l.map diff).sum = ∑ w ∈ C.children v, diff w := by
      rw [← hl, List.sum_toFinset _ hn]
      rfl
    refine (Piece.delta_trans (guide v) mid (actual v)).trans (add_le_add ?_ h₂)
    rw [h₀, h₁, ← hs]
    exact h₃
  have h := C.telescope_cost χ diff hzero hstep
  have he : ∑ v ∈ C.internal, χ v =
      6 * (U + 2 : ℝ) * (C.disorderWeight + C.overflowWeight) := by
    unfold CopyBudget.disorderWeight CopyBudget.overflowWeight
    rw [← sum_add_distrib, mul_sum]
    exact sum_congr rfl fun v _ => by unfold χ; ring
  rw [he] at h
  exact (show (actual C.root).length - (guide C.root).length ≤ diff C.root by
    unfold diff Piece.Δ
    linarith [dist_nonneg (x := (guide C.root).first) (y := (actual C.root).first),
      dist_nonneg (x := (guide C.root).last) (y := (actual C.root).last)]).trans h

theorem batch_path_cost {L r d E D : ℝ} {N : ℕ}
    (g : ℕ) (hL : 0 ≤ L) (hr : 0 ≤ r) (hbottom : N * r ≤ L)
    (P : List (Y × Y)) (hn : P.length ≤ N) (hclose : ∀ q ∈ P, dist q.1 q.2 ≤ 3 * r)
    (hguide : d ≤ L) (hincoming : E ≤ L / 2)
    (hdisorder : D ≤ disorderConstant g * L)
    (hoverflow : ∃ Ov : ℝ, Ov ≤ overflowConstant g * L ∧
      linearLength (P.map Prod.snd) - d ≤ 6 * (preferredCount g + 2 : ℝ) * (D + Ov)) :
    E + linearLength (P.map Prod.fst) ≤ batchConstant g * L := by
  obtain ⟨Ov, hov, hrearr⟩ := hoverflow
  have hpay := mul_le_mul_of_nonneg_left (add_le_add hdisorder hov)
    (show 0 ≤ 6 * (preferredCount g + 2 : ℝ) by positivity)
  unfold batchConstant
  nlinarith only [linearLength_restore P hr hn hclose, hbottom, hguide, hincoming,
    hpay, hrearr, hL]

end DeterministicInsertion.Extension
