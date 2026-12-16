module

public import DeterministicInsertion.Extensions.ArrayExecutable

/-! Resource bounds for the loops and integer words of the executable array allocator. -/

@[expose] public section

open Finset
open scoped BigOperators Classical

namespace DeterministicInsertion.Extension

variable {α : Type*}

theorem BinaryDistance.width_le_of_fits {D : BinaryDistance} {B : ℕ} (h : D.Fits B) :
    D.width ≤ B+1 := by
  have hlt : 2^B < (2:ℕ)^(B+1) := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)
  exact max_le (Nat.size_le.mpr (h.2.1.trans_lt hlt)) (Nat.size_le.mpr (h.2.2.trans_lt hlt))

theorem addDistance_fits {a b : BinaryDistance} {A B : ℕ} (ha : a.Fits A) (hb : b.Fits B) :
    (addDistance a b).Fits (A+B+1) := by
  have h₀ := Nat.mul_le_mul ha.2.1 hb.2.2
  have h₁ := Nat.mul_le_mul hb.2.1 ha.2.2
  have h₂ := Nat.mul_le_mul ha.2.2 hb.2.2
  rw [← pow_add] at h₀ h₁ h₂
  change 1 ≤ a.den * b.den ∧ a.num * b.den + b.num * a.den ≤ 2^(A+B+1) ∧
    a.den * b.den ≤ 2^(A+B+1)
  refine ⟨addDistance_den ha.1 hb.1, ?_, ?_⟩
  · rw [Nat.add_comm B A] at h₁
    rw [pow_succ]
    omega
  · exact h₂.trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))

theorem distancePath_fits (d : α → α → BinaryDistance) (B : ℕ) (a : α) (l : List α)
    (h : ∀ x ∈ a :: l, ∀ y ∈ a :: l, (d x y).Fits B) :
    (distancePath d a l).Fits ((B+1) * l.length) := by
  induction l generalizing a with
  | nil => exact ⟨le_rfl, by simp [distancePath,zeroDistance], by simp [distancePath,zeroDistance]⟩
  | cons b l ih =>
    have h₁ := h a List.mem_cons_self b (List.mem_cons_of_mem _ List.mem_cons_self)
    have h₂ := ih b (fun x hx y hy => h x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))
    have he : B + (B+1)*l.length + 1 = (B+1)*(b::l).length := by simp [Nat.mul_add]; omega
    rw [← he]
    exact addDistance_fits h₁ h₂

theorem distanceCycle_fits (d : α → α → BinaryDistance) (B : ℕ) (l : List α)
    (h : ∀ x ∈ l, ∀ y ∈ l, (d x y).Fits B) :
    (distanceCycle d l).Fits ((B+1) * l.length) := by
  cases l with
  | nil => exact ⟨le_rfl, by simp [distanceCycle,zeroDistance], by simp [distanceCycle,zeroDistance]⟩
  | cons a l =>
    have hs (x : α) (hx : x ∈ a :: l ++ [a]) : x ∈ a :: l := by
      simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx ⊢
      tauto
    have he := distancePath_fits d B a (l ++ [a]) (fun x hx y hy => h x (hs x hx) y (hs y hy))
    simpa [distanceCycle] using he

theorem binaryBand_abs {D : BinaryDistance} {j : ℤ} (he : binaryBand D = some (some j)) :
    j.natAbs ≤ 2 * D.width + 1 := by
  unfold binaryBand at he
  split at he
  · simp at he
  split at he
  · simp at he
  cases ht : roundBinary D D.width with
  | none => simp [ht] at he
  | some k =>
    have hk : k ∈ roundCandidates D.width := List.mem_of_find?_eq_some ht
    have h := candidate_exponent_bound hk
    simp only [ht, Option.map_some, Option.some.injEq] at he
    split at he <;> omega

theorem slotFraction_fits (D : BinaryDistance) (left : Bool) (g : ℕ) (j : ℤ) (B K : ℕ)
    (hD : D.Fits B) (h₁ : j.natAbs ≤ 2*K) (h₂ : (j-g).natAbs ≤ 2*K) :
    (slotFraction D left g j).1.natAbs ≤ 2^(B+8*K+4) ∧
      (slotFraction D left g j).2 ≤ 2^(B+8*K+4) := by
  let u := binaryScale j
  let v := binaryScale (j-g)
  obtain ⟨hu₁,hu₂⟩ := binaryScale_size h₁
  obtain ⟨hv₁,hv₂⟩ := binaryScale_size h₂
  let A : ℕ := 2^B
  let T : ℕ := 2^(4*K)
  let I : ℤ := if left then -(D.num : ℤ) else D.num
  have ha : I.natAbs ≤ A := by cases left <;> simpa [I,A] using hD.2.1
  have hU₁ : u.num ≤ T := hu₁
  have hU₂ : u.den ≤ T := hu₂
  have hV₁ : v.num ≤ T := hv₁
  have hV₂ : v.den ≤ T := hv₂
  have hh : 16 * A * T * T = 2^(B+8*K+4) := by
    dsimp [A,T]
    rw [show B+8*K+4 = 4+B+(4*K)+(4*K) by omega, pow_add, pow_add, pow_add]
    rfl
  rw [← hh]
  constructor
  · change ((I * (u.den : ℤ) + 3 * (u.num : ℤ) * (D.den : ℤ)) * (2 * (v.den : ℤ))).natAbs ≤ _
    rw [Int.natAbs_mul]
    refine (Nat.mul_le_mul (Int.natAbs_add_le ..) (le_refl _)).trans ?_
    simp only [Int.natAbs_mul, Int.natAbs_natCast, show (2 : ℤ).natAbs = 2 from rfl,
      show (3 : ℤ).natAbs = 3 from rfl]
    calc
      _ ≤ (A*T+3*T*A)*(2*T) :=
        Nat.mul_le_mul (Nat.add_le_add (Nat.mul_le_mul ha hU₂)
          (Nat.mul_le_mul (Nat.mul_le_mul_left 3 hU₁) hD.2.2)) (Nat.mul_le_mul_left 2 hV₂)
      _ = 8*A*T*T := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))
  · change D.den * u.den * v.num ≤ _
    calc
      _ ≤ A*T*T := Nat.mul_le_mul (Nat.mul_le_mul hD.2.2 hU₂) hV₁
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))

def divideWord (d : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, _ => (0,0)
  | k+1, a =>
    let (q,r) := divideWord d k (a/2)
    let s := 2*r + a%2
    if d ≤ s then (2*q+1,s-d) else (2*q,s)

theorem divideWord_eq {a d k : ℕ} (ha : a < 2^k) (hd : 0 < d) :
    divideWord d k a = (a/d,a%d) := by
  induction k generalizing a with
  | zero =>
    have h : a = 0 := by simpa using ha
    simp [h,divideWord]
  | succ k ih =>
    have h₀ : a/2 < 2^k := (Nat.div_lt_iff_lt_mul (by decide)).mpr (by simpa [pow_succ] using ha)
    rw [divideWord, ih h₀]
    let b := a/2
    let q := b/d
    let r := b%d
    let s := 2*r + a%2
    have hr : r < d := Nat.mod_lt _ hd
    have hs : s < 2*d := by
      have h := Nat.mod_lt a (by decide : 0 < 2)
      dsimp [s]; omega
    have hA : s + d*(2*q) = a := by
      calc
        _ = a%2 + 2*(r+d*q) := by dsimp [s]; ring
        _ = a%2 + 2*b := by rw [Nat.mod_add_div]
        _ = a := Nat.mod_add_div _ _
    change (if d ≤ s then (2*q+1,s-d) else (2*q,s)) = _
    split
    · rename_i h
      obtain ⟨hq,he⟩ := (Nat.div_mod_unique hd).mpr
        (show s-d + d*(2*q+1) = a ∧ s-d < d by rw [Nat.mul_add, Nat.mul_one]; omega)
      rw [hq,he]
    · rename_i h
      obtain ⟨hq,he⟩ := (Nat.div_mod_unique hd).mpr ⟨hA,lt_of_not_ge h⟩
      rw [hq,he]

namespace Routing

variable {V : Type*} [DecidableEq V] (C : Routing V)

theorem firstCopies_length_le (seen l : List (CopyId V)) : (firstCopies seen l).length ≤ l.length := by
  induction l generalizing seen with
  | nil => rfl
  | cons a l ih =>
    rw [firstCopies]
    split <;> simp only [List.length_cons]
    · exact (ih seen).trans (Nat.le_succ _)
    · exact Nat.succ_le_succ (ih _)

@[simp] theorem tickets_length (i : ℕ) (past l : List (CopyId V)) :
    (C.tickets i past l).length = l.length := by
  simpa only [List.length_map] using congrArg List.length (C.tickets_children i past l)

theorem parents_length_le (i : ℕ) (l : List (CopyId V)) : (C.parents i l).length ≤ l.length := by
  unfold parents
  exact (firstCopies_length_le ..).trans_eq (by simp)

@[simp] theorem cells_length (i h : ℕ) (l : List (CopyId V)) : (C.cells i h l).length = l.length := by
  simpa only [List.length_map] using congrArg List.length (C.cells_keys i h l)

theorem cells_address_le (i h : ℕ) (l : List (CopyId V)) (n : ℕ)
    (hn : l.length ≤ n) (hser : ∀ a ∈ l, a.serial ≤ n)
    (hQ : 0 < C.overflow) (hbin : ∀ k w, C.bin k w < C.preferred)
    (a : CopyId V) (x : ℕ) (hx : (a,some x) ∈ C.cells i h l) :
    x < (n+1)*C.radix^h := by
  induction h generalizing i l a x with
  | zero =>
    obtain ⟨u,hu,he⟩ := List.mem_map.mp hx
    have hs : u.serial = x := Option.some.inj (congrArg Prod.snd he)
    simpa [← hs] using Nat.lt_succ_of_le (hser u hu)
  | succ h ih =>
    let ps := C.parents i l
    have hlen : ps.length ≤ n := (C.parents_length_le ..).trans hn
    have hps (a) (ha : a ∈ ps) : a.serial ≤ n := by
      have hh := C.parents_serial_lt ha hQ (fun a _ => hbin i a.node)
      let r := C.childHistory i a.node l
      have hs : r.length ≤ l.length := by simpa [r,childHistory] using List.length_filter_le _ l
      have hm : localCopies (C.bin i) C.overflow r ≤ r.length := by
        cases r with
        | nil => simp [localCopies]
        | cons b r =>
          simp only [localCopies, List.isEmpty_cons, Bool.false_eq_true, ite_false, List.length_cons]
          have h := Nat.div_le_self (overflowUsed (C.bin i) (b :: r) - 1) C.overflow
          have h' : overflowUsed (C.bin i) (b::r) ≤ r.length + 1 := Nat.sub_le ..
          omega
      exact hh.le.trans (hm.trans (hs.trans hn))
    obtain ⟨t,ht,he⟩ := List.mem_map.mp hx
    have hslot := C.ticket_slot_lt ht hQ (fun u _ => hbin _ _)
    let coarse := C.cells (i+1) h ps
    have hmatch : ((coarse.find? (fun p => p.1 = t.above)).bind Prod.snd).map
        (fun c => c * C.radix + t.slot) = some x := congrArg Prod.snd he
    obtain ⟨z,hz,hz'⟩ := Option.map_eq_some_iff.mp hmatch
    obtain ⟨r,hr,he'⟩ := Option.bind_eq_some_iff.mp hz
    have hrmem := List.mem_of_find?_eq_some hr
    have hrmem' : (r.1,some z) ∈ coarse := by simpa only [← he', Prod.mk.eta] using hrmem
    have hco := ih (i+1) ps hlen hps r.1 z hrmem'
    calc
      x = z * C.radix + t.slot := hz'.symm
      _ < (z+1) * C.radix := by rw [Nat.add_mul, Nat.one_mul]; omega
      _ ≤ _ := by
        rw [pow_succ, ← Nat.mul_assoc]
        exact Nat.mul_le_mul_right _ hco

/-- In the scan model one layer forms its tickets twice, deduplicates parents,
and finds each ticket's coarse cell. `parent` and `bin` are costs of callbacks in
word operations; a history of length at most `m` needs at most three passes for
preferred slots, each with a scan-based deduplication. -/
def layerOps (m parent bin : ℕ) : ℕ :=
  32 * (m+1)^3 * (parent+bin+1)

def cellsOps (i : ℕ) (parent bin : ℕ) : ℕ → List (CopyId V) → ℕ
  | 0, l => l.length + 1
  | h+1,l => layerOps l.length parent bin + cellsOps (i+1) parent bin h (C.parents i l)

theorem cellsOps_le (i h parent bin : ℕ) (l : List (CopyId V)) (n : ℕ) (hn : l.length ≤ n) :
    C.cellsOps i parent bin h l ≤ (h+1) * layerOps n parent bin := by
  induction h generalizing i l with
  | zero =>
    simp only [cellsOps, Nat.zero_add, Nat.one_mul]
    have ha : n+1 ≤ (n+1)^3 := by
      simpa only [pow_one] using (pow_le_pow_right₀ (show 1 ≤ n+1 by omega) (by decide : 1 ≤ 3))
    exact (Nat.add_le_add_right hn _).trans (ha.trans (by unfold layerOps; nlinarith))
  | succ h ih =>
    rw [cellsOps, Nat.add_mul, Nat.one_mul]
    refine (Nat.add_le_add ?_ (ih (i+1) _ ((C.parents_length_le ..).trans hn))).trans_eq (Nat.add_comm ..)
    unfold layerOps
    gcongr

end Routing

end DeterministicInsertion.Extension
