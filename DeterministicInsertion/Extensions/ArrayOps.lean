module

public import DeterministicInsertion.Extensions.ArrayWork

/-!
# Operation counts along the code of the array allocator

The functions of this file count the operations of the executable array allocator
(`binaryArray`, `binaryStream`, `binaryStreamStep` and the functions they call), following their
code with Lean's strict evaluation, as `BitCost` does for the guide. A count is an `Ops`: a number
of word operations, of multiplications, and of divisions.

## What is counted

* *Word operations*: every comparison (of integers, of ages, of copies, of slots, of levels with
  `WithTop`), zero test, addition, subtraction, negation, minimum or maximum, `Int.toNat`, bit
  length (`Nat.size`, one pass over a word), product by a constant `2`, `4` or `8` (a shift, as
  `2 * B` in `candidateOps`), every cell of a list that the code builds, copies or traverses
  (`map`, `filter`, `filterMap`, `++`, `zipIdx`, `drop`, `length`, `getElem?`, `List.range`,
  and the steps of `find?` and of the membership tests), and every record (structure) that the
  code builds: an entry, a distance, a copy, a ticket, a batch, a stream state, a routing.
  Pattern matching, pairs and `Option` wrappers are not charged.
* *Multiplications*: every other product. A power `a ^ e` is formed by repeated multiplication
  (`Nat.pow` and `Int.pow`), with `e` multiplications, as in `probeCells`.
* *Divisions*: every quotient and remainder (`/` and `%` on `ℕ` and `ℤ`).

A decision procedure is charged the largest number of comparisons that it can make where the
exact number depends on the data: the test `∀ y ∈ IH, x ≠ y` of `List.dedup` (`dedupOps`), the
membership tests `x ∈ seen` of `Routing.firstCopies` (two comparisons of components per copy of
`seen`) and `pref x ∈ preferredUsed pref history` (one comparison per slot used), the comparisons
of keys (`beforeOps`, as `orderCells`), and the merges of `List.mergeSort` (`mergeSortOps`). The
searches of `find?` are charged exactly (`findOps`).

The calls of the functions of a routing are counted by `RouteOps`, and the step of the guide
inside `binaryStreamStep` (`adaptiveBinaryStep`) is counted by `stepCells` of `AdaptiveBinary`.

## Prices

`Ops.cells K` prices a count at word size `K`: a word operation costs `K + 1` cells (one pass over
a word of `K + 1` bits, with its sign), a multiplication `mulCells K K` (schoolbook, one shifted
addition per bit of the multiplier), and a division `divCells K K` (schoolbook long division as in
`divideWord`). These are prices of the operations on words whose absolute values are below
`2 ^ K`; `ArrayComplexity` shows that the operands of the allocator fit the word size
`wordLimit q n B` at which it is charged.
-/

@[expose] public section

open Finset
open scoped BigOperators

namespace DeterministicInsertion.Extension

/-- Numbers of operations: word operations, multiplications, and divisions (see the module
documentation). -/
@[ext] structure Ops where
  word : ℕ
  mul : ℕ
  div : ℕ

namespace Ops

instance : AddCommMonoid Ops where
  zero := ⟨0, 0, 0⟩
  add a b := ⟨a.word + b.word, a.mul + b.mul, a.div + b.div⟩
  add_assoc _ _ _ := Ops.ext (Nat.add_assoc ..) (Nat.add_assoc ..) (Nat.add_assoc ..)
  zero_add _ := Ops.ext (Nat.zero_add _) (Nat.zero_add _) (Nat.zero_add _)
  add_zero _ := Ops.ext (Nat.add_zero _) (Nat.add_zero _) (Nat.add_zero _)
  add_comm _ _ := Ops.ext (Nat.add_comm ..) (Nat.add_comm ..) (Nat.add_comm ..)
  nsmul k a := ⟨k * a.word, k * a.mul, k * a.div⟩
  nsmul_zero _ := Ops.ext (Nat.zero_mul _) (Nat.zero_mul _) (Nat.zero_mul _)
  nsmul_succ _ _ := Ops.ext (Nat.succ_mul ..) (Nat.succ_mul ..) (Nat.succ_mul ..)

instance : Preorder Ops where
  le a b := a.word ≤ b.word ∧ a.mul ≤ b.mul ∧ a.div ≤ b.div
  le_refl a := ⟨le_rfl, le_rfl, le_rfl⟩
  le_trans _ _ _ h₁ h₂ := ⟨h₁.1.trans h₂.1, h₁.2.1.trans h₂.2.1, h₁.2.2.trans h₂.2.2⟩

@[simp] theorem zero_word : (0 : Ops).word = 0 := rfl
@[simp] theorem zero_mul : (0 : Ops).mul = 0 := rfl
@[simp] theorem zero_div : (0 : Ops).div = 0 := rfl
@[simp] theorem add_word (a b : Ops) : (a + b).word = a.word + b.word := rfl
@[simp] theorem add_mul (a b : Ops) : (a + b).mul = a.mul + b.mul := rfl
@[simp] theorem add_div (a b : Ops) : (a + b).div = a.div + b.div := rfl
@[simp] theorem smul_word (k : ℕ) (a : Ops) : (k • a).word = k * a.word := rfl
@[simp] theorem smul_mul (k : ℕ) (a : Ops) : (k • a).mul = k * a.mul := rfl
@[simp] theorem smul_div (k : ℕ) (a : Ops) : (k • a).div = k * a.div := rfl

theorem le_def {a b : Ops} : a ≤ b ↔ a.word ≤ b.word ∧ a.mul ≤ b.mul ∧ a.div ≤ b.div := Iff.rfl

/-- Proves an equality of counts component by component. -/
macro "ops_eq" : tactic => `(tactic| (ext <;> simp <;> ring_nf))

/-- Proves an inequality of counts component by component, by linear arithmetic. -/
macro "ops_le" : tactic => `(tactic| (refine ⟨?_, ?_, ?_⟩ <;> simp <;> omega))

/-- `k` word operations. -/
def words (k : ℕ) : Ops := ⟨k, 0, 0⟩
/-- `k` multiplications. -/
def mults (k : ℕ) : Ops := ⟨0, k, 0⟩
/-- `k` divisions. -/
def divs (k : ℕ) : Ops := ⟨0, 0, k⟩

@[simp] theorem words_word (k : ℕ) : (words k).word = k := rfl
@[simp] theorem words_mul (k : ℕ) : (words k).mul = 0 := rfl
@[simp] theorem words_div (k : ℕ) : (words k).div = 0 := rfl
@[simp] theorem mults_word (k : ℕ) : (mults k).word = 0 := rfl
@[simp] theorem mults_mul (k : ℕ) : (mults k).mul = k := rfl
@[simp] theorem mults_div (k : ℕ) : (mults k).div = 0 := rfl
@[simp] theorem divs_word (k : ℕ) : (divs k).word = 0 := rfl
@[simp] theorem divs_mul (k : ℕ) : (divs k).mul = 0 := rfl
@[simp] theorem divs_div (k : ℕ) : (divs k).div = k := rfl

@[simp] theorem sum_word {β : Type*} (l : List β) (f : β → Ops) :
    (l.map f).sum.word = (l.map fun x => (f x).word).sum := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [ih]

@[simp] theorem sum_mul {β : Type*} (l : List β) (f : β → Ops) :
    (l.map f).sum.mul = (l.map fun x => (f x).mul).sum := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [ih]

@[simp] theorem sum_div {β : Type*} (l : List β) (f : β → Ops) :
    (l.map f).sum.div = (l.map fun x => (f x).div).sum := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [ih]

theorem zero_le (a : Ops) : 0 ≤ a := ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩

@[gcongr] theorem add_le_add {a b c d : Ops} (h₁ : a ≤ b) (h₂ : c ≤ d) : a + c ≤ b + d :=
  ⟨Nat.add_le_add h₁.1 h₂.1, Nat.add_le_add h₁.2.1 h₂.2.1, Nat.add_le_add h₁.2.2 h₂.2.2⟩

@[gcongr] theorem smul_le_smul {k k' : ℕ} {a b : Ops} (hk : k ≤ k') (h : a ≤ b) : k • a ≤ k' • b :=
  ⟨Nat.mul_le_mul hk h.1, Nat.mul_le_mul hk h.2.1, Nat.mul_le_mul hk h.2.2⟩

@[gcongr] theorem words_le_words {k k' : ℕ} (h : k ≤ k') : words k ≤ words k' :=
  ⟨h, le_rfl, le_rfl⟩

@[gcongr] theorem mults_le_mults {k k' : ℕ} (h : k ≤ k') : mults k ≤ mults k' :=
  ⟨le_rfl, h, le_rfl⟩

@[gcongr] theorem divs_le_divs {k k' : ℕ} (h : k ≤ k') : divs k ≤ divs k' :=
  ⟨le_rfl, le_rfl, h⟩

theorem le_add_right (a b : Ops) : a ≤ a + b :=
  ⟨Nat.le_add_right _ _, Nat.le_add_right _ _, Nat.le_add_right _ _⟩

theorem le_add_left (a b : Ops) : a ≤ b + a :=
  ⟨Nat.le_add_left _ _, Nat.le_add_left _ _, Nat.le_add_left _ _⟩

theorem ite_le {p : Prop} [Decidable p] {a b c : Ops} (ha : a ≤ c) (hb : b ≤ c) :
    (if p then a else b) ≤ c := by
  split <;> assumption

theorem ite_le_add {p : Prop} [Decidable p] (a b : Ops) : (if p then a else b) ≤ a + b := by
  split
  · exact le_add_right a b
  · exact le_add_left b a

theorem succ_smul (k : ℕ) (b : Ops) : (k + 1) • b = b + k • b :=
  Ops.ext (by simp [Nat.succ_mul, Nat.add_comm]) (by simp [Nat.succ_mul, Nat.add_comm])
    (by simp [Nat.succ_mul, Nat.add_comm])

theorem sum_le {β : Type*} {l : List β} {f : β → Ops} {b : Ops} (h : ∀ x ∈ l, f x ≤ b) :
    (l.map f).sum ≤ l.length • b := by
  induction l with
  | nil => exact zero_le _
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, succ_smul]
    exact add_le_add (h x List.mem_cons_self) (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

/-- The cells of a count at word size `K`: `K + 1` per word operation, `mulCells K K` per
multiplication, and `divCells K K` per division. -/
def cells (K : ℕ) (a : Ops) : ℕ := a.word * (K + 1) + a.mul * mulCells K K + a.div * divCells K K

theorem cells_mono (K : ℕ) {a b : Ops} (h : a ≤ b) : a.cells K ≤ b.cells K := by
  unfold cells
  have h₁ := Nat.mul_le_mul_right (K + 1) h.1
  have h₂ := Nat.mul_le_mul_right (mulCells K K) h.2.1
  have h₃ := Nat.mul_le_mul_right (divCells K K) h.2.2
  omega

end Ops

open Ops

section Generic

/-- The operations of `l.find? test` (and of `l.any test`): the search examines the elements of
`l` up to the first one that passes `test`, and examining `a` takes `cost a`. -/
def findOps {β : Type*} (test : β → Bool) (cost : β → Ops) : List β → Ops
  | [] => 0
  | a :: l => cost a + if test a then 0 else findOps test cost l

/-- The operations of `l.dedup`, which is the right fold `l.pwFilter (· ≠ ·)`: each element is
compared with the elements kept from the rest of the list (charged the largest number of
comparisons that the test `∀ y ∈ IH, x ≠ y` can make) and kept with one cell. -/
def dedupOps {β : Type*} [DecidableEq β] : List β → Ops
  | [] => 0
  | _ :: l => dedupOps l + words (l.dedup.length + 1)

/-- The operations of `List.mergeSort` on a list of `m` elements, when a comparison is one word
operation. A list of one element is copied with one cell. For `m ≥ 2` the sort computes the length
`m` (`m` steps) and `k = (m + 1) / 2` (an addition and a shift), splits the list
(`MergeSort.Internal.splitInTwo`: `List.splitAt k` conses the first `k` elements onto an
accumulator and reverses it, `2k` cells), sorts both halves, and merges them: at most one
comparison and one cell for each of the `m` elements of the result (the largest number that
`List.merge` can make). -/
def mergeSortOps : ℕ → Ops
  | 0 => 0
  | 1 => words 1
  | m + 2 => words (3 * (m + 2) + 2 + 2 * ((m + 3) / 2)) + mergeSortOps ((m + 3) / 2) +
      mergeSortOps ((m + 2) / 2)

/-- The operations of `binaryScale j`: the powers `3 ^ |j|` and `2 ^ |j|` (repeated
multiplication), the record, and for a negative `j = -(n + 1)` the two additions `n + 1`. -/
def scaleOps : ℤ → Ops
  | .ofNat n => mults (2 * n) + words 1
  | .negSucc n => mults (2 * (n + 1)) + words 3

end Generic

section Slots

variable {V : Type*}

/-- The operations of `preferredUsed pref l = (l.map pref).toFinset` when a call `pref v` takes
`prefOps v`: the calls with the cells of `map`, and the deduplication of the slots
(`List.toFinset` is `List.dedup`). -/
def preferredUsedOps (pref : V → ℕ) (prefOps : V → Ops) (l : List V) : Ops :=
  (l.map fun v => prefOps v + words 1).sum + dedupOps (l.map pref)

/-- The operations of `overflowUsed pref l = l.length - (preferredUsed pref l).card`: the
traversal of `l` for its length, the preferred slots used (`preferredUsedOps`), the traversal of
their list for the cardinality, and the subtraction. -/
def overflowUsedOps (pref : V → ℕ) (prefOps : V → Ops) (l : List V) : Ops :=
  words l.length + preferredUsedOps pref prefOps l + words ((preferredUsed pref l).card + 1)

/-- The operations of `localSlot pref U Q history x`: the test
`pref x ∈ preferredUsed pref history` (the call `pref x`, the slots used, and one comparison per
slot used); then either the two computations of `overflowUsed pref history`, its quotient and its
remainder by `Q` and the addition of `U`, or the second call `pref x`. -/
def localSlotOps (pref : V → ℕ) (prefOps : V → Ops) (history : List V) (x : V) : Ops :=
  prefOps x + preferredUsedOps pref prefOps history + words (preferredUsed pref history).card +
    if pref x ∈ preferredUsed pref history then
      overflowUsedOps pref prefOps history + divs 1 + overflowUsedOps pref prefOps history +
        divs 1 + words 1
    else prefOps x

end Slots

/-- The operations of the calls of the two functions of a routing: `parent i v` for
`C.parent i v`, and `bin i v` for `C.bin i v`. -/
structure RouteOps (V : Type*) where
  parent : ℕ → V → Ops
  bin : ℕ → V → Ops

namespace Routing

variable {V : Type*} [DecidableEq V] (C : Routing V) (P : RouteOps V)

/-- The operations of `C.childHistory i p past`: for each copy of `past`, the call `C.parent i`
on its node and the comparison with `p` (one word operation: the nodes of the allocator are
ages); for each copy kept, the cells of `filter` and of `map`. -/
def childHistoryOps (i : ℕ) (p : V) (past : List (CopyId V)) : Ops :=
  (past.map fun c => P.parent i c.node + words 1).sum +
    words (2 * (C.childHistory i p past).length)

/-- The operations of `C.ticket i past x`: the parent `p = C.parent i x.node`, the history
`C.childHistory i p past`, the slot `localSlot (C.bin i) C.preferred C.overflow history x.node`
(each call of `C.bin i` counted by `P.bin i`), and the records of the copy of the parent and of
the ticket. -/
def ticketOps (i : ℕ) (past : List (CopyId V)) (x : CopyId V) : Ops :=
  let p := C.parent i x.node
  P.parent i x.node + C.childHistoryOps P i p past +
    localSlotOps (C.bin i) (P.bin i) (C.childHistory i p past) x.node + words 2

/-- The operations of `C.tickets i past l`: for each copy `x`, its ticket, the list
`past ++ [x]` (a copy of `past` and one cell), and the cell of the result. -/
def ticketsOps (i : ℕ) : List (CopyId V) → List (CopyId V) → Ops
  | _, [] => 0
  | past, x :: r => C.ticketOps P i past x + words (past.length + 2) + ticketsOps i (past ++ [x]) r

/-- The operations of `firstCopies seen l`: for each copy `x`, the test `x ∈ seen` (two comparisons
of components per copy of `seen`), and if `x` is new, the cells of `x :: seen` and of the
result. -/
def firstCopiesOps : List (CopyId V) → List (CopyId V) → Ops
  | _, [] => 0
  | seen, x :: r => words (2 * seen.length) +
      if x ∈ seen then firstCopiesOps seen r else words 2 + firstCopiesOps (x :: seen) r

/-- The operations of `C.parents i l`: the tickets, the cells of `map Ticket.above`, and
`firstCopies`. -/
def parentsOps (i : ℕ) (l : List (CopyId V)) : Ops :=
  C.ticketsOps P i [] l + words l.length +
    firstCopiesOps [] ((C.tickets i [] l).map Ticket.above)

/-- The operations of `C.cells i depth l`: at depth `0`, one cell per copy; otherwise the parent
copies `ps` (`parentsOps`), the cells `coarse` of `ps` one layer up, the tickets of `l` (formed a
second time), and for each ticket the search of its parent copy in `coarse` (two comparisons of
components per cell examined), the cell of `map`, and, if the address of the parent copy is
found, the radix `C.preferred + C.overflow`, a multiplication and an addition. -/
def cellsOps (i : ℕ) : ℕ → List (CopyId V) → Ops
  | 0, l => words l.length
  | depth + 1, l =>
    let ps := C.parents i l
    let coarse := C.cells (i + 1) depth ps
    C.parentsOps P i l + cellsOps (i + 1) depth ps + C.ticketsOps P i [] l +
      ((C.tickets i [] l).map fun t =>
        findOps (fun p => p.1 = t.above) (fun _ => words 2) coarse + words 1 +
          match (coarse.find? fun p => p.1 = t.above).bind Prod.snd with
          | none => 0
          | some _ => words 2 + mults 1).sum

/-- The operations of `C.sortedCells l h`: the cells, the cells of `filterMap`, and the sort by
address (`mergeSortOps`, one comparison of addresses per comparison of the sort). -/
def sortedCellsOps (l : List (CopyId V)) (h : ℕ) : Ops :=
  C.cellsOps P 0 h l + words (C.cells 0 h l).length +
    mergeSortOps ((C.cells 0 h l).filterMap fun p => p.2.map (p.1, ·)).length

end Routing

section Binary

variable {α : Type*}

/-- The operations of `recordAt s a`: the search of `find?` (one comparison of ages per entry
examined) and the record `Entry.root s.first` of the default of `getD`. -/
def recordAtOps (s : State α) (a : ℕ) : Ops :=
  findOps (fun p => p.age = a) (fun _ => words 1) s.entries + words 1

/-- The operations of `recordClimb s lo k a`: step `k + 1` climbs `k` steps, finds the record `p`
of the result (`recordAtOps`), forms the level `lo + k + 1` (two additions), and tests `p.At`
(one comparison); if the test fails, the result is the age of the parent of `p` (`parentAge`, a
pattern match). -/
def recordClimbOps (s : State α) (lo : ℤ) : ℕ → ℕ → Ops
  | 0, _ => 0
  | k + 1, a => recordClimbOps s lo k a + recordAtOps s (recordClimb s lo k a) + words 3

/-- The operations of `recordAncestor s lo j a`: the number of steps `(j - lo).toNat` (two word
operations) and the climb. -/
def recordAncestorOps (s : State α) (lo j : ℤ) (a : ℕ) : Ops :=
  words 2 + recordClimbOps s lo (j - lo).toNat a

/-- The operations of `slotFraction D left g j`: `binaryScale j`, the exponent `j - g`,
`binaryScale (j - g)`, the signed numerator (a negation or a copy), six multiplications, one
addition, and the product by `2` (a shift). -/
def slotFractionOps (g : ℕ) (j : ℤ) : Ops :=
  scaleOps j + words 1 + scaleOps (j - g) + words 1 + mults 6 + words 2

/-- The operations of `decide (x.before p)`: the keys of `x` and `p` (`Entry.key` copies the
address and appends the terminal token, three word operations per token) and their comparison by
`List.decidableLex`, at most eight word operations per pair of tokens examined, as in
`orderCells`. -/
def beforeOps (x p : Entry α) : Ops :=
  words (3 * (x.key.length + p.key.length) + 8 * lexCells x.key p.key)

/-- The operations of `rationalSlot d g j p x`: the side `decide (x.before p)`, the fraction
`slotFraction`, the division `a.1 / (a.2 : ℤ)` (one division of the absolute values, and at most
two word operations for the sign), and `Int.toNat`. -/
def rationalSlotOps (g : ℕ) (j : ℤ) (p x : Entry α) : Ops :=
  beforeOps x p + slotFractionOps g j + divs 1 + words 3

/-- The operations of `binaryPreferred g = (12 * 3 ^ g + 2 ^ g - 1) / 2 ^ g`: the powers `2 ^ g`
and `3 ^ g`, the product by `12`, an addition, a subtraction and a division. -/
def preferredOps (g : ℕ) : Ops := mults (2 * g + 1) + words 2 + divs 1

/-- The operations of `binaryOverflow g = (2 * 3 ^ g + 2 ^ g - 1) / 2 ^ g`: the powers `2 ^ g`
and `3 ^ g`, the product by `2` (a shift), an addition, a subtraction and a division. -/
def overflowOps (g : ℕ) : Ops := mults (2 * g) + words 3 + divs 1

/-- The operations of `binaryRadix g = binaryPreferred g + binaryOverflow g`. -/
def radixOps (g : ℕ) : Ops := preferredOps g + overflowOps g + words 1

/-- The operations of `binaryRootCopies g`: the product `Y = 4 ^ g * binaryOverflow g`; the power
`9 ^ g` and its product by `15`, the power `6 ^ g`, the sum and its product by `3`; the addition
of `Y`, a subtraction, the division by `Y`, and the addition of `1`. -/
def rootCopiesOps (g : ℕ) : Ops := mults (3 * g + 3) + overflowOps g + words 4 + divs 1

/-- The operations of the two functions of `binaryRouting d s base g`. A call `parent i v` forms
the levels `bandLevel base g i` and `bandLevel base g (i + 1)` (a multiplication and an addition
each, and the addition `i + 1`) and climbs with `recordAncestor`. A call `bin i u` forms the same
two levels, climbs from `u` to its ancestor `p`, computes `binaryPreferred g - 1`, finds the
records of `p` and `u`, computes the slot (`rationalSlotOps`), and takes a minimum. -/
def binaryRouteOps (s : State α) (base : ℤ) (g : ℕ) : RouteOps ℕ where
  parent i v := words 3 + mults 2 +
    recordAncestorOps s (bandLevel base g i) (bandLevel base g (i + 1)) v
  bin i u :=
    let j := bandLevel base g (i + 1)
    let p := recordAncestor s (bandLevel base g i) j u
    words 3 + mults 2 + recordAncestorOps s (bandLevel base g i) j u + preferredOps g +
      words 1 + recordAtOps s p + recordAtOps s u +
      rationalSlotOps g j (recordAt s p) (recordAt s u) + words 1

/-- The operations of `binarySite d s x`: the search of `find?` (one zero test of a numerator per
entry examined) and the record `Entry.root s.first` of the default of `getD`. -/
def binarySiteOps (d : α → α → BinaryDistance) (s : State α) (x : α) : Ops :=
  findOps (fun p => (d p.point x).num = 0) (fun _ => words 1) s.entries + words 1

/-- The operations of `binaryCopies d s base batch`: `zipIdx` (a cell and an increment per
request); for each request `x`, its site `p` (`binarySiteOps`), the minimum of `base` and the
birth `p.birth.untopD 0`, the climb to the level `base` (`recordAncestorOps`), the record of the
copy, and the cell of `map`. -/
def copiesOps (d : α → α → BinaryDistance) (s : State α) (base : ℤ) (batch : List α) : Ops :=
  words (2 * batch.length) + (batch.map fun x =>
    let p := binarySite d s x
    binarySiteOps d s x + words 1 + recordAncestorOps s (min (p.birth.untopD 0) base) base p.age +
      words 2).sum

/-- The operations of the test `depthFits g N h`, decided as a conjunction: the comparison
`0 < h`, and if it holds, the products `g * h` (twice), the powers `2 ^ (g * h)` and
`3 ^ (g * h)`, the product by `N`, and the comparison. -/
def depthTestOps (g h : ℕ) : Ops :=
  words 1 + if 0 < h then mults (2 * (g * h) + 3) + words 1 else 0

/-- The operations of `binaryDepth g N`: the test `0 < g`; then `Nat.find` tests
`depthFits g N h` for `h = 0, 1, …` up to its result, with an increment after each failed
test. -/
def depthOps (g N : ℕ) : Ops :=
  words 1 + if 0 < g then
    ((List.range (binaryDepth g N + 1)).map (depthTestOps g)).sum + words (binaryDepth g N)
  else 0

/-- The operations of `binaryReservation g s b = binaryRootCopies g * binaryRadix g ^ h` with
`h = binaryDepth g (b.capacity s)`: the two constants, the capacity `s ^ b.number`, the depth, the
power, and the product. -/
def reservationOps (g s : ℕ) (b : Batch) : Ops :=
  rootCopiesOps g + radixOps g + mults b.number + depthOps g (b.capacity s) +
    mults (binaryDepth g (b.capacity s)) + mults 1

/-- The operations of `binaryOccupied d s g N j batch`: the depth `h` (`depthOps`), the base level
`j - g * h`, the record of the routing with `binaryPreferred g` and `binaryOverflow g`, the copies
(`copiesOps`), the sorted cells (`Routing.sortedCellsOps`, with `binaryRouteOps` for the calls of
the functions of the routing), and `filterMap`, which looks up each request by its serial number
(`serial + 1` steps of `getElem?`) and writes one cell. -/
def occupiedOps (d : α → α → BinaryDistance) (s : State α) (g N : ℕ) (j : ℤ) (batch : List α) :
    Ops :=
  let h := binaryDepth g N
  let base := j - (g : ℤ) * h
  let C := binaryRouting d s base g
  let l := binaryCopies d s base batch
  depthOps g N + mults 1 + words 1 + preferredOps g + overflowOps g + words 1 +
    copiesOps d s base batch + C.sortedCellsOps (binaryRouteOps s base g) l h +
    ((C.sortedCells l h).map fun a => words (a.1.serial + 2)).sum

/-- The operations of `suffix xs m = xs.drop (xs.length - m)`: the length of `xs`, a
subtraction, and the steps of `drop`. -/
def suffixOps (xs : List α) (m : ℕ) : Ops := words (xs.length + 1 + (xs.length - m))

/-- The operations of the function `read` of `binaryStreamStep` on a batch `b`: the capacity
`s ^ b.number`, the suffix of the arrivals, and the placement `binaryOccupied`. -/
def readOps (d : α → α → BinaryDistance) (t : State α) (g s : ℕ) (xs : List α) (b : Batch) : Ops :=
  mults b.number + suffixOps xs b.used +
    occupiedOps d t g (b.capacity s) b.level (suffix xs b.used)

namespace StreamState

/-- The operations of `a.layoutWith size`, when `size b` takes `sizeOps b`: the offset
`a.offsetWith size` (the size of each batch but the open one, a cell of `map` and an addition of
the sum for each, and the addition of `a.initial`), the shifted open interval (an addition and a
cell per cell), and the copy of the sealed cells by `++`. -/
def layoutWithOps (sizeOps : Batch → Ops) (a : StreamState α) : Ops :=
  (a.batches.tail.map sizeOps).sum + words (2 * a.batches.tail.length + 1) +
    words (2 * a.active.length + a.sealed.length)

/-- The operations of `a.stepWith size s read x j`, when `size b` takes `sizeOps b` and `read b`
takes `readOps b`. Without a band (`zeroStep`): an addition, the copy of the sealed cells with
one new cell, and the record. With a band `j`: the records of the new batch, the comparisons
of the level and of the number of requests used with the capacity `s ^ b.number`, the placement
`read`, and either `grow` (a cell and a record) or `launchWith` (the layout `a.layoutWith size`,
a cell and a record). -/
def stepWithOps (sizeOps readOps : Batch → Ops) (s : ℕ) (a : StreamState α) : Option ℤ → Ops
  | none => words (a.sealed.length + 3)
  | some j =>
    match a.batches with
    | [] => words 2 + readOps (newBatch j) + layoutWithOps sizeOps a + words 2
    | b :: _ =>
      words 1 +
        if b.level = j then
          mults b.number + words 1 +
            if b.used < b.capacity s then words 2 + readOps {b with used := b.used + 1} + words 2
            else words 2 + readOps ⟨j, b.number + 1, 1⟩ + layoutWithOps sizeOps a + words 2
        else words 2 + readOps (newBatch j) + layoutWithOps sizeOps a + words 2

end StreamState

/-- The operations of `distancePath d a l`: for each point, `addDistance` (three multiplications,
an addition, and the record), and the record `zeroDistance` at the end. -/
def pathOps (l : List α) : Ops := mults (3 * l.length) + words (2 * l.length + 1)

/-- The operations of `distanceCycle d l`: the list `l.tail ++ [l.head]` (a copy of the tail and
one cell) and the path along it. -/
def cycleOps : List α → Ops
  | [] => words 1
  | a :: l => words (l.length + 1) + pathOps (l ++ [a])

/-- The operations of `binaryBand D`: the zero tests of `D.den` and of `D.num`; then the width
`D.width` (two bit lengths and a maximum), the search `roundBinary D D.width` over the candidates
`roundCandidates D.width` (building the list, `candidateOps`; for each candidate `j` examined,
`binaryScale j`, the two products of `D.le` and the comparison), and for the level `k` found, the
test `(binaryScale k).le D` and possibly `k - 1`. -/
def bandOps (D : BinaryDistance) : Ops :=
  words 1 + if D.den = 0 then 0 else words 1 + if D.num = 0 then 0 else
    words (3 + candidateOps D.width) +
      findOps (fun j => D.le (binaryScale j)) (fun j => scaleOps j + mults 2 + words 1)
        (roundCandidates D.width) +
      match roundBinary D D.width with
      | none => 0
      | some k => scaleOps k + mults 2 + words 1 + if (binaryScale k).le D then 0 else words 1

/-- The operations of `binaryStreamStep d g s a x` besides the step of the guide
(`adaptiveBinaryStep`, counted by `stepCells`). If the guide returns a state `t`: the tour
`t.tour` (a cell per entry), its length `distanceCycle d t.tour` (`cycleOps`), and its band
(`bandOps`); if the band is computed, the list `a.1 ++ [x]` and the step of the stream state
(`StreamState.stepWithOps`, with `reservationOps` for the calls of `binaryReservation g s` and
`readOps` for the placements). -/
def streamStepOps (d : α → α → BinaryDistance) (g s : ℕ) (a : BinaryStreamState α) (x : α) : Ops :=
  match adaptiveBinaryStep d a.2.1 x with
  | some (some t) =>
    words t.entries.length + cycleOps t.tour + bandOps (distanceCycle d t.tour) +
      match binaryBand (distanceCycle d t.tour) with
      | none => 0
      | some band => words (a.1.length + 1) +
          a.2.2.stepWithOps (reservationOps g s) (readOps d t g s (a.1 ++ [x])) s band
  | _ => 0

/-- The operations of `binaryCutoff q`: the product `7 * q` (twice), `binaryRootCopies` and
`binaryRadix` of `7 * q`, the product by `8` (a shift), the product of the two constants, the
addition of `1`, and the power with exponent `q`. -/
def cutoffOps (q : ℕ) : Ops :=
  mults 1 + rootCopiesOps (7 * q) + words 1 + mults 1 + radixOps (7 * q) + mults 1 + words 1 +
    mults q

/-- The operations of `Nat.nthRoot.go k a fuel guess`: each step forms `guess ^ (k + 1)` (with
the addition `k + 1`), `a / guess ^ (k + 1)`, `(k + 1) * guess`, the sum, its quotient by
`k + 2`, and compares it with `guess`. -/
def nthRootGoOps (k a : ℕ) : ℕ → ℕ → Ops
  | 0, _ => 0
  | fuel + 1, guess =>
    let next := (a / guess ^ (k + 1) + (k + 1) * guess) / (k + 2)
    words 5 + mults (k + 2) + divs 2 + if next < guess then nthRootGoOps k a fuel next else 0

/-- The operations of `Nat.nthRoot q a` (Newton's method for `q ≥ 2`, starting from `a`). -/
def nthRootOps : ℕ → ℕ → Ops
  | 0, _ => 0
  | 1, _ => 0
  | k + 2, a => nthRootGoOps k a a a

/-- The operations of `binaryGrowth n q`: the test `q = 0`, and otherwise `n - 1`, its `q`-th root,
and the addition of `1`. -/
def growthOps (n q : ℕ) : Ops := words 1 + if q = 0 then 0 else words 2 + nthRootOps q (n - 1)

/-- The operations of `binaryArray d q n xs` done once: `binaryCutoff q` and its comparison with
`n`; if `n` is not below the cutoff, `binaryGrowth n q` and the product `7 * q` (twice, for the
stream and for the sizes of the final layout). -/
def setupOps (q n : ℕ) : Ops :=
  cutoffOps q + words 1 + if n < binaryCutoff q then 0 else growthOps n q + mults 2

end Binary

end DeterministicInsertion.Extension
