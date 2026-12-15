module

public import DeterministicInsertion.Online

/-!
# A polynomial binary work bound

The arithmetic cost model counts schoolbook bit cells and linear passes over words.
An addition uses one carry cell per bit. A multiplication uses one shifted addition
per multiplier bit. This is a bound for an implementation of the rule, not a timing
claim about a particular Lean compiler or arbitrary code supplied as a distance oracle.
-/

@[expose] public section

open Finset
open scoped BigOperators

namespace DeterministicInsertion

def addWord : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, carry => carry
  | w + 1, a, b, carry =>
    let c := a % 2 + b % 2 + carry
    c % 2 + 2 * addWord w (a / 2) (b / 2) (c / 2)

theorem addWord_eq {a b w carry : ℕ} (ha : a < 2 ^ w) (hb : b < 2 ^ w) :
    addWord w a b carry = a + b + carry := by
  induction w generalizing a b carry with
  | zero =>
    norm_num at ha hb
    have ha' : a = 0 := by omega
    have hb' : b = 0 := by omega
    simp [addWord, ha', hb']
  | succ w ih =>
    have ha' : a / 2 < 2 ^ w := (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr
      (by simpa only [pow_succ] using ha)
    have hb' : b / 2 < 2 ^ w := (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr
      (by simpa only [pow_succ] using hb)
    rw [addWord, ih ha' hb']
    have h₀ := Nat.mod_add_div a 2
    have h₁ := Nat.mod_add_div b 2
    have h₂ := Nat.mod_add_div (a % 2 + b % 2 + carry) 2
    omega

def mulWord (w : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | k + 1, a, b =>
    addWord (w + k + 1) (2 * mulWord w k a (b / 2)) (if b % 2 = 1 then a else 0) 0

theorem mulWord_eq {w k a b : ℕ} (ha : a < 2 ^ w) (hb : b < 2 ^ k) :
    mulWord w k a b = a * b := by
  induction k generalizing b with
  | zero =>
    have hb' : b = 0 := by simpa using hb
    simp [mulWord, hb']
  | succ k ih =>
    have hd : b / 2 < 2 ^ k := (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr
      (by simpa only [pow_succ] using hb)
    rw [mulWord, ih hd, addWord_eq]
    · have hmod : b % 2 = 0 ∨ b % 2 = 1 := by have := Nat.mod_lt b (by decide : 0 < 2); omega
      have h := Nat.mod_add_div b 2
      rcases hmod with h0 | h1
      · simp only [h0, Nat.zero_ne_one, ite_false, add_zero]
        calc
          2 * (a * (b / 2)) = a * (0 + 2 * (b / 2)) := by ring
          _ = a * b := by rw [← h0, h]
      · simp only [h1, ite_true, add_zero]
        calc
          2 * (a * (b / 2)) + a = a * (1 + 2 * (b / 2)) := by ring
          _ = a * b := by rw [← h1, h]
    · rw [pow_succ, pow_add]
      have hm : a * (b / 2) < 2 ^ w * 2 ^ k :=
        (Nat.mul_le_mul_right _ ha.le).trans_lt (Nat.mul_lt_mul_of_pos_left hd (Nat.pow_pos (by decide)))
      simpa only [Nat.mul_comm 2] using Nat.mul_lt_mul_of_pos_right hm (by decide : 0 < 2)
    · by_cases h : b % 2 = 1
      · rw [ite_eq_left h]
        exact ha.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
      · rw [ite_eq_right h]
        exact Nat.pow_pos (by decide)

def mulCells (w : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => mulCells w k + (w + k + 1)

theorem mulCells_bound (w k : ℕ) : mulCells w k ≤ k * (w + k) := by
  induction k with
  | zero => simp [mulCells]
  | succ k ih =>
    rw [mulCells]
    calc
      _ ≤ k * (w + k) + (w + k + 1) := Nat.add_le_add_right ih _
      _ ≤ k * (w + k + 1) + (w + k + 1) :=
        Nat.add_le_add_right (Nat.mul_le_mul_left k (by omega)) _
      _ = _ := by ring

theorem candidate_exponent_bound {B : ℕ} {j : ℤ} (hj : j ∈ roundCandidates B) :
    j.natAbs ≤ 2 * B := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hj
  have hi' := List.mem_range.mp hi
  omega

theorem binaryCrossProducts_bound {B : ℕ} {d : BinaryDistance}
    (hd : d.Fits B) {j : ℤ} (hj : j ∈ roundCandidates B) :
    d.num * (binaryScale j).den ≤ 2 ^ (5 * B) ∧
      (binaryScale j).num * d.den ≤ 2 ^ (5 * B) := by
  obtain ⟨ha, hb⟩ := binaryScale_size (candidate_exponent_bound hj)
  constructor
  · exact (Nat.mul_le_mul hd.2.1 hb).trans_eq (by rw [← pow_add]; congr 1; omega)
  · exact (Nat.mul_le_mul ha hd.2.2).trans_eq (by rw [← pow_add]; congr 1; omega)

theorem Runs.address_length_le_age {α : Type*} [MetricSpace α] {xs : List α} {s : State α}
    (h : Runs xs s) {p : Entry α} (hp : p ∈ s.entries) : p.address.length ≤ p.age := by
  induction h generalizing p with
  | first x => simp [List.mem_singleton.mp hp, Entry.root]
  | @next xs s x hs hx ih =>
    rcases (State.mem_insert hx).mp hp with rfl | hp
    · have hm := (s.select_spec x hx).1
      have hage := hs.hierarchy.2.1 (s.select x hx).center hm
      have hlen := ih hm
      change ((s.select x hx).center.address ++ branchKey _ _ _).length ≤ s.entries.length
      simp only [List.length_append, branchKey, List.length_singleton]
      omega
    · exact ih hp

def lexCells {α : Type*} [DecidableEq α] : List α → List α → ℕ
  | a :: l, b :: r => 1 + if a = b then lexCells l r else 0
  | _, _ => 0

theorem lexCells_le {α : Type*} [DecidableEq α] (l r : List α) : lexCells l r ≤ l.length := by
  induction l generalizing r with
  | nil => rfl
  | cons a l ih =>
    cases r with
    | nil => simp [lexCells]
    | cons b r =>
      simp only [lexCells, List.length_cons]
      have h := ih r
      split <;> omega

def orderCells {α : Type*} (p : Entry α) : List (Entry α) → ℕ
  | [] => 0
  | q :: r => 1 + 3 * lexCells p.key q.key + (if p.before q then 0 else orderCells p r)

theorem orderCells_le {α : Type*} (p : Entry α) (l : List (Entry α)) :
    orderCells p l ≤ l.length * (1 + 3 * p.key.length) := by
  induction l with
  | nil => simp [orderCells]
  | cons q l ih =>
    have h := lexCells_le p.key q.key
    rw [orderCells, List.length_cons, Nat.add_mul, one_mul]
    split <;> omega

theorem Runs.new_key_length_le {α : Type*} [MetricSpace α] {xs : List α} {s : State α}
    (h : Runs xs s) (x : α) (hx : s.Fresh x) :
    (s.newEntry x hx).key.length ≤ s.entries.length + 1 := by
  let c := s.select x hx
  have hm := (s.select_spec x hx).1
  have ha := h.address_length_le_age hm
  have hb := h.hierarchy.2.1 c.center hm
  change c.center.address.length ≤ c.center.age at ha
  change ((c.center.address ++ branchKey _ _ _) ++ [terminalToken]).length ≤ _
  simp only [List.length_append, branchKey, List.length_singleton]
  omega

def probeCells (B : ℕ) : ℕ :=
  (4 * B + 2) * (mulCells (5 * B + 1) (5 * B + 1) + 5 * B + 2) + 5 * B + 2

def updateWork (n B : ℕ) : ℕ :=
  (n + 1) * (4 * B + 1) * probeCells B +
    16 * (n + 2) ^ 2 * (n + 5 * B + 2) + 2 * mulCells (5 * B + 1) (5 * B + 1)

def updatePolynomial (n B : ℕ) : ℕ :=
  (n + 1) * (4 * B + 1) *
    ((4 * B + 2) * ((5 * B + 1) * (10 * B + 2) + 5 * B + 2) + 5 * B + 2) +
    16 * (n + 2) ^ 2 * (n + 5 * B + 2) + 2 * ((5 * B + 1) * (10 * B + 2))

theorem updateWork_polynomial (n B : ℕ) : updateWork n B ≤ updatePolynomial n B := by
  have hm := mulCells_bound (5 * B + 1) (5 * B + 1)
  have he : 5 * B + 1 + (5 * B + 1) = 10 * B + 2 := by omega
  rw [he] at hm
  unfold updateWork probeCells updatePolynomial
  gcongr

theorem scan_cell_bound {α : Type*} [MetricSpace α] (d : α → α → BinaryDistance)
    (B : ℕ) (s : State α) (x : α) :
    binaryProbes d B s x * probeCells B ≤ updatePolynomial s.entries.length B := by
  refine (Nat.mul_le_mul_right _ (binaryProbes_bound d B s x)).trans ?_
  refine le_trans ?_ (updateWork_polynomial _ _)
  unfold updateWork
  omega

noncomputable def distinctUpdateCells {α : Type*} [MetricSpace α] (d : α → α → BinaryDistance)
    (B : ℕ) (s : State α) (x : α) (hx : s.Fresh x) : ℕ :=
  binaryProbes d B s x * probeCells B +
    (orderCells (s.newEntry x hx) s.entries + 6 * (s.entries.length + 2)) *
      (s.entries.length + 5 * B + 2) + 2 * mulCells (5 * B + 1) (5 * B + 1)

theorem Runs.distinctUpdateCells_le {α : Type*} [MetricSpace α] {xs : List α} {s : State α}
    (h : Runs xs s) (d : α → α → BinaryDistance) (B : ℕ) (x : α) (hx : s.Fresh x) :
    distinctUpdateCells d B s x hx ≤ updateWork s.entries.length B := by
  have hprobe := Nat.mul_le_mul_right (probeCells B) (binaryProbes_bound d B s x)
  let n := s.entries.length
  have hkey : (s.newEntry x hx).key.length ≤ n + 1 := h.new_key_length_le x hx
  have horder := (orderCells_le (s.newEntry x hx) s.entries).trans
    (Nat.mul_le_mul_left n (Nat.add_le_add_left (Nat.mul_le_mul_left 3 hkey) 1))
  have h₀ : n ≤ n + 2 := by omega
  have h₁ : 1 + 3 * (n + 1) ≤ 4 * (n + 2) := by omega
  have h₂ : orderCells (s.newEntry x hx) s.entries ≤ 4 * (n + 2) ^ 2 := by
    exact horder.trans (by
      calc
        n * (1 + 3 * (n + 1)) ≤ (n + 2) * (4 * (n + 2)) := Nat.mul_le_mul h₀ h₁
        _ = _ := by ring)
  have h₃ : n + 2 ≤ (n + 2) ^ 2 := by nlinarith
  have h₄ : orderCells (s.newEntry x hx) s.entries + 6 * (n + 2) ≤ 16 * (n + 2) ^ 2 := by omega
  unfold distinctUpdateCells updateWork
  exact Nat.add_le_add (Nat.add_le_add hprobe (Nat.mul_le_mul_right _ h₄)) (le_refl _)

theorem prefix_work_polynomial (n B : ℕ) :
    ∑ i ∈ range n, updateWork i B ≤ n * updatePolynomial n B := by
  calc
    _ ≤ ∑ _ ∈ range n, updatePolynomial n B := by
      refine sum_le_sum fun i hi => (updateWork_polynomial i B).trans ?_
      have h : i ≤ n := (mem_range.mp hi).le
      unfold updatePolynomial
      gcongr
    _ = _ := by simp

theorem updateWork_mono {a b B : ℕ} (h : a ≤ b) : updateWork a B ≤ updateWork b B := by
  unfold updateWork
  gcongr

noncomputable def prefixWork {α : Type*} [MetricSpace α] (xs : List α) (B : ℕ) : ℕ :=
  ∑ i ∈ range xs.length,
    updateWork ((onlineCore (xs.take i)).elim 0 (fun s => s.entries.length)) B

theorem actual_prefix_work_polynomial {α : Type*} [MetricSpace α] (xs : List α) (B : ℕ) :
    prefixWork xs B ≤ xs.length * updatePolynomial xs.length B := by
  classical
  refine le_trans (sum_le_sum fun i hi => updateWork_mono ?_) (prefix_work_polynomial xs.length B)
  cases he : onlineCore (xs.take i) with
  | none => exact Nat.zero_le _
  | some s =>
    exact (onlineCore_entry_length_le he).trans (by simp [List.length_take])

end DeterministicInsertion
