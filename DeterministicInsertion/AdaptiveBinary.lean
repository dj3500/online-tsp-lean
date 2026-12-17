module

public import DeterministicInsertion.BitCost
public import Mathlib.Data.Nat.Size

/-!
# The adaptive binary implementation and its work

The implementation `adaptiveBinaryTour` runs `adaptiveBinaryStep` on each arrival and then
writes out the tour with its repeated requests from distances only (`distanceExpand`). Each step
reads its search range from the new distance row (`rowWidth`): no bound on the number of
requests or on the distances is provided in advance.

## The count

`stepCells d n B previous x` counts the operations of `adaptiveBinaryStep d previous x` along
its code path and prices them with the prices of `BitCost`, at word size `B` and for ages and
counters at most `n + 1`:
* the first arrival builds the initial state: three word operations (the state, its root entry
  and one list cell);
* every later step computes the search range `rowWidth d x s.entries` (Lean evaluates this
  argument before the step branches): the bit lengths of the numerator and of the denominator of
  each row distance and two maxima, four word operations per entry; then it makes the
  repeated-request scan `binaryRepeated`, one zero test per entry examined (`repeatedTests`).
  A repeated request stops there;
* a new request calls `binaryInsert` with that search range (`distinctUpdateCells`: for the root
  and for every entry, the list of candidate levels, the probes and the `At` test; the
  `preferred` tests of the scan; the side test of the selected center; the new address; and the
  key comparisons of the ordered insertion).

`outputCells d n B arrivals word` prices writing out the tour `distanceExpand d arrivals word`
(`expandOps`).

`arrivalCells d xs i` charges arrival `i`: the step that receives `xs[i]` in the state
`onlineCore (xs.take i)`, and the output of the tour after it, both with `n = i` and at the word
size `pairWidth d (xs.take (i + 1))`, the largest width of a distance between two requests
received so far, including `xs[i]`. For an exact oracle, `onlineCore (xs.take i)` is the state of
the implementation before arrival `i` (`adaptiveBinaryCore_eq`). `adaptivePrefixWork d xs` is
the sum of these charges. For every oracle, arrival `i` costs at most
`updateWork i (pairWidth d (xs.take (i + 1)))` (`arrivalCells_le`, from `stepCells_le`), hence at
most `5000 ((i + 1)³ + (i + 1) B⁴)` when the distances between the first `i + 1` requests have
width at most `B` (`arrivalCells_polynomial`), and the prefix at most
`xs.length * updatePolynomial xs.length B` when all distances between requests of `xs` have width
at most `B` (`adaptive_prefix_work_polynomial`).

## Word sizes

`step_operands` shows that, for an exact oracle, every operand of every arithmetic operation of
arrival `i` fits the word size of its charge. With `B = pairWidth d (xs.take (i + 1))`:
* the state has at most `i` entries, so that ages are below `i`, and the search range is at most
  `B`;
* the row distances `d p.point x` (read by `rowWidth`, `binaryRepeated` and the probes) and the
  distances read by the output are below `2 ^ B`;
* the candidate exponents `j` satisfy `|j| ≤ 2B`, so `binaryScale j` is at most `2 ^ (4B)` and
  the cross products of a probe are below `2 ^ (5B)`;
* the operands of the side test of the selected center `c` with parent `(a, _)` are
  `d a c.point`, a distance between two earlier requests, and `d a x`; both are below `2 ^ B`,
  and the cross products are below `2 ^ (2B)`;
* every birth compared by `Entry.At`, every level compared by `Offer.preferred`, and every level
  of a token of a key (of the state or of the new entry) is at most `2B + 1` in absolute value,
  and every age is at most the number of entries.

It is assembled from `step_row_operands` and `step_side_operands`, which hold for every oracle,
and from `step_key_operands` (through `onlineCore_birth_abs` and `onlineCore_token_abs`) and
`output_operands`.

The array allocator runs the same steps for its guide, without writing out the tour; `prefixWork`
counts them at one word size for all prefixes.
-/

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

theorem BinaryDistance.lt_of_width {d : BinaryDistance} {B : ℕ} (h : d.width ≤ B) :
    d.num < 2 ^ B ∧ d.den < 2 ^ B :=
  ⟨Nat.size_le.mp ((le_max_left _ _).trans h), Nat.size_le.mp ((le_max_right _ _).trans h)⟩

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

/-- The largest width of a distance between two points of `l`. -/
def pairWidth (d : α → α → BinaryDistance) (l : List α) : ℕ :=
  (l.flatMap fun a => l.map fun b => (d a b).width).foldr max 0

private theorem le_foldr_max {l : List ℕ} {m : ℕ} (h : m ∈ l) : m ≤ l.foldr max 0 := by
  induction l with
  | nil => exact (List.not_mem_nil h).elim
  | cons a l ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

private theorem foldr_max_le {l : List ℕ} {B : ℕ} (h : ∀ m ∈ l, m ≤ B) : l.foldr max 0 ≤ B := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons a l ih =>
    exact max_le (h a List.mem_cons_self) (ih fun m hm => h m (List.mem_cons_of_mem _ hm))

theorem width_le_pairWidth {d : α → α → BinaryDistance} {l : List α} {a b : α} (ha : a ∈ l)
    (hb : b ∈ l) : (d a b).width ≤ pairWidth d l :=
  le_foldr_max (List.mem_flatMap.mpr ⟨a, ha, List.mem_map.mpr ⟨b, hb, rfl⟩⟩)

theorem pairWidth_le {d : α → α → BinaryDistance} {l : List α} {B : ℕ}
    (h : ∀ a ∈ l, ∀ b ∈ l, (d a b).width ≤ B) : pairWidth d l ≤ B :=
  foldr_max_le fun m hm => by
    obtain ⟨a, ha, hm⟩ := List.mem_flatMap.mp hm
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hm
    exact h a ha b hb

theorem pairWidth_mono {d : α → α → BinaryDistance} {l r : List α} (h : l ⊆ r) :
    pairWidth d l ≤ pairWidth d r :=
  pairWidth_le fun _ ha _ hb => width_le_pairWidth (h ha) (h hb)

theorem pairWidth_take_le (d : α → α → BinaryDistance) (l : List α) {i j : ℕ} (h : i ≤ j) :
    pairWidth d (l.take i) ≤ pairWidth d (l.take j) :=
  pairWidth_mono (List.take_subset_take_left l h)

theorem pairWidth_take_le_self (d : α → α → BinaryDistance) (l : List α) (i : ℕ) :
    pairWidth d (l.take i) ≤ pairWidth d l :=
  pairWidth_mono (List.take_subset i l)

def adaptiveBinaryStep (d : α → α → BinaryDistance) (previous : Option (State α)) (x : α) :
    Option (Option (State α)) :=
  binaryOnlineStep d (previous.elim 0 (fun s => rowWidth d x s.entries)) previous x

/-- The cells of `adaptiveBinaryStep d previous x`, priced at word size `B` with ages and
counters at most `n + 1`: three word operations for the first arrival; afterwards four word
operations per entry for `rowWidth d x s.entries`, the zero tests of `binaryRepeated`, and,
for a new request, the cells of `binaryInsert d (rowWidth d x s.entries) s x`. -/
def stepCells (d : α → α → BinaryDistance) (n B : ℕ) : Option (State α) → α → ℕ
  | none, _ => 3 * (n + 5 * B + 2)
  | some s, x =>
    (4 * s.entries.length + repeatedTests d s x) * (n + 5 * B + 2) +
      if binaryRepeated d s x then 0 else distinctUpdateCells d n B (rowWidth d x s.entries) s x

/-- The cells of writing out the tour `distanceExpand d arrivals word`, priced at word size `B`
with counters at most `n + 1`. -/
def outputCells (d : α → α → BinaryDistance) (n B : ℕ) (arrivals word : List α) : ℕ :=
  expandOps d arrivals word * (n + 5 * B + 2)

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

/-- The implementation: the binary steps, then the tour with its repeated requests, written
from distances only. -/
def adaptiveBinaryTour (d : α → α → BinaryDistance) (xs : List α) : Option (List α) :=
  (adaptiveBinaryCore d xs).map fun
    | none => []
    | some s => distanceExpand d xs s.tour

theorem adaptiveBinaryTour_eq [DecidableEq α] (d : α → α → BinaryDistance) (xs : List α)
    (hval : ∀ a b, ((d a b).value : ℝ) = dist a b) (hden : ∀ a b, 0 < (d a b).den) :
    adaptiveBinaryTour d xs = some (onlineTour xs) := by
  rw [adaptiveBinaryTour, adaptiveBinaryCore_eq d xs hval hden, Option.map_some, onlineTour]
  cases onlineCore xs with
  | none => rfl
  | some s => exact congrArg some (distanceExpand_eq d hval hden xs s.tour)

/-- The cells counted at word size `B` for one step and the output after it are at most
`updateWork n B`, for every oracle, when `n` bounds the number of earlier arrivals, `B` the widths
of the new row (hence the search range), and `n + 1` the lengths of the arrivals and of the tour
that are written out. These cells bound the cost of the step only when `B` also bounds the
operands of the side test and of the output, as for `B = pairWidth d (ys ++ [x])`
(`arrivalCells_le`, `step_operands`) or for a `B` that bounds all distances (`prefixWork`). -/
theorem stepCells_le (d : α → α → BinaryDistance) {ys : List α} {x : α} {n B : ℕ}
    (hn : ys.length ≤ n) (hB : ∀ a ∈ ys, (d a x).width ≤ B) {arrivals word : List α}
    (ha : arrivals.length ≤ n + 1) (hw : word.length ≤ n + 1) :
    stepCells d n B (onlineCore ys) x + outputCells d n B arrivals word ≤ updateWork n B := by
  classical
  have hout : expandOps d arrivals word ≤ 6 * (n + 1) ^ 2 :=
    (expandOps_le d arrivals word).trans (by nlinarith)
  unfold outputCells updateWork
  cases he : onlineCore ys with
  | none =>
    have h₁ : 3 + 6 * (n + 1) ^ 2 ≤ 20 * (n + 2) ^ 2 + 4 * (n + 1) * (4 * B + 1) := by nlinarith
    have h₂ := Nat.mul_le_mul_right (n + 5 * B + 2) (Nat.add_le_add_left hout 3)
    have h₃ := Nat.mul_le_mul_right (n + 5 * B + 2) h₁
    rw [Nat.add_mul] at h₂
    simp only [stepCells]
    omega
  | some s =>
    obtain ⟨ds, hs⟩ := onlineCore_runs he
    have hm : s.entries.length ≤ n := (onlineCore_entry_length_le he).trans hn
    have hw : rowWidth d x s.entries ≤ B :=
      rowWidth_le fun p hp => hB _ (onlineCore_entry_mem he hp)
    have hrep := repeatedTests_le d s x
    have hins := hs.distinctUpdateCells_le d x hm hw
    have h₁ : 4 * s.entries.length + repeatedTests d s x + 14 * (n + 2) ^ 2 + 6 * (n + 1) ^ 2 ≤
        20 * (n + 2) ^ 2 := by nlinarith
    have h₂ : (4 * s.entries.length + repeatedTests d s x) * (n + 5 * B + 2) +
        (14 * (n + 2) ^ 2 + 4 * (n + 1) * (4 * B + 1)) * (n + 5 * B + 2) +
        expandOps d arrivals word * (n + 5 * B + 2) ≤
        (20 * (n + 2) ^ 2 + 4 * (n + 1) * (4 * B + 1)) * (n + 5 * B + 2) := by
      rw [← Nat.add_mul, ← Nat.add_mul]
      exact Nat.mul_le_mul_right _ (by omega)
    simp only [stepCells]
    split <;> omega

/-- The cells charged for arrival `i` of `xs`: the step that receives `xs[i]` in the state
`onlineCore (xs.take i)`, and the output of the tour after it, both priced at the word size
`pairWidth d (xs.take (i + 1))` of the distances between the requests received so far, with
ages and counters at most `i + 1`. -/
noncomputable def arrivalCells (d : α → α → BinaryDistance) (xs : List α) (i : Fin xs.length) : ℕ :=
  stepCells d i.val (pairWidth d (xs.take (i.val + 1))) (onlineCore (xs.take i.val)) xs[i] +
    outputCells d i.val (pairWidth d (xs.take (i.val + 1))) (xs.take (i.val + 1))
      ((onlineCore (xs.take (i.val + 1))).elim [] State.tour)

/-- The work of a prefix: the cells charged for each arrival (`arrivalCells`). -/
noncomputable def adaptivePrefixWork (d : α → α → BinaryDistance) (xs : List α) : ℕ :=
  ∑ i : Fin xs.length, arrivalCells d xs i

/-- Every single arrival costs at most `updateWork i B`, where `B` is the largest width of a
distance between the first `i + 1` requests; `updateWork_polynomial` bounds it by
`updatePolynomial i B = O(i ^ 3 + i * B ^ 4)`, and `arrivalCells_polynomial` by the explicit
`5000 ((i + 1)³ + (i + 1) B⁴)`. -/
theorem arrivalCells_le (d : α → α → BinaryDistance) (xs : List α) (i : Fin xs.length) :
    arrivalCells d xs i ≤ updateWork i.val (pairWidth d (xs.take (i.val + 1))) := by
  classical
  have hsplit : xs.take i.val ++ [xs[i]] = xs.take (i.val + 1) :=
    List.take_append_getElem i.isLt
  have hx : xs[i] ∈ xs.take (i.val + 1) := hsplit ▸ List.mem_append_right _ List.mem_cons_self
  have hlen : (xs.take (i.val + 1)).length ≤ i.val + 1 := by simp [List.length_take]
  have hword : ((onlineCore (xs.take (i.val + 1))).elim [] State.tour).length ≤ i.val + 1 := by
    cases he : onlineCore (xs.take (i.val + 1)) with
    | none => exact Nat.zero_le _
    | some t =>
      simpa [State.tour] using (onlineCore_entry_length_le he).trans hlen
  exact stepCells_le d (by simp [List.length_take]) (fun a ha => width_le_pairWidth
    (List.take_subset_take_left xs (Nat.le_succ _) ha) hx) hlen hword

/-- The polynomial `updatePolynomial n B` is at most `5000 ((n + 1)³ + (n + 1) B⁴)`. -/
private theorem updatePolynomial_le_explicit (n B : ℕ) :
    updatePolynomial n B ≤ 5000 * ((n + 1) ^ 3 + (n + 1) * B ^ 4) := by
  unfold updatePolynomial
  cases B with
  | zero =>
    zify
    rw [← sub_nonneg]
    ring_nf
    positivity
  | succ b =>
    rcases le_total b n with h | h <;> obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    all_goals
      zify
      rw [← sub_nonneg]
      ring_nf
      positivity

/-- **The bit operations of a single arrival.** The `t`-th insertion, arrival `i = t - 1` of `xs`,
costs at most `5000 (t³ + t B⁴)` bit operations if the numerators and denominators of the
distances between the first `t` requests have at most `B` bits (`BinaryDistance.width`). This is
the explicit form of the bound `O(t³ + t B⁴)` for the `t`-th request in Section
`sec:implementation` (Repeated requests and running time); it follows from `arrivalCells_le` and
`updateWork_polynomial`. -/
theorem arrivalCells_polynomial (d : α → α → BinaryDistance) (xs : List α) (i : Fin xs.length)
    (B : ℕ) (hB : ∀ a ∈ xs.take (i.val + 1), ∀ b ∈ xs.take (i.val + 1), (d a b).width ≤ B) :
    arrivalCells d xs i ≤ 5000 * ((i.val + 1) ^ 3 + (i.val + 1) * B ^ 4) :=
  (arrivalCells_le d xs i).trans ((updateWork_le_updateWork le_rfl (pairWidth_le hB)).trans
    ((updateWork_polynomial _ _).trans (updatePolynomial_le_explicit _ _)))

theorem adaptive_prefix_work_polynomial (d : α → α → BinaryDistance) (xs : List α) (B : ℕ)
    (hB : ∀ a ∈ xs, ∀ b ∈ xs, (d a b).width ≤ B) :
    adaptivePrefixWork d xs ≤ xs.length * updatePolynomial xs.length B := by
  calc
    _ ≤ ∑ i : Fin xs.length, updateWork i.val B :=
      sum_le_sum fun i _ => (arrivalCells_le d xs i).trans (updateWork_le_updateWork le_rfl
        (pairWidth_le fun a ha b hb => hB a (List.take_subset _ _ ha) b (List.take_subset _ _ hb)))
    _ = ∑ i ∈ range xs.length, updateWork i B := Fin.sum_univ_eq_sum_range (updateWork · B) _
    _ ≤ _ := prefix_work_polynomial _ _

/-- The work of the guide of the array allocator (`binaryStreamStep`): step `i` is
`stepCells d i B` on `onlineCore (xs.take i)` and `xs[i]`, as in `arrivalCells` but without
writing out the tour and priced at one word size `B`, which bounds the widths of all distances
between requests of `xs` in `actual_prefix_work_polynomial`. -/
noncomputable def prefixWork (d : α → α → BinaryDistance) (xs : List α) (B : ℕ) : ℕ :=
  ∑ i : Fin xs.length, stepCells d i.val B (onlineCore (xs.take i.val)) xs[i]

theorem actual_prefix_work_polynomial (d : α → α → BinaryDistance) (xs : List α) (B : ℕ)
    (hB : ∀ a ∈ xs, ∀ b ∈ xs, (d a b).width ≤ B) :
    prefixWork d xs B ≤ xs.length * updatePolynomial xs.length B := by
  classical
  calc
    _ ≤ ∑ i : Fin xs.length, updateWork i.val B := by
      refine sum_le_sum fun i _ => le_trans (Nat.le_add_right _ _)
        (stepCells_le d (arrivals := []) (word := []) (by simp [List.length_take])
          (fun a ha => hB a (List.take_subset _ _ ha) _ (List.getElem_mem i.isLt))
          (Nat.zero_le _) (Nat.zero_le _))
    _ = ∑ i ∈ range xs.length, updateWork i B := Fin.sum_univ_eq_sum_range (updateWork · B) _
    _ ≤ _ := prefix_work_polynomial _ _

section Operands

variable (d : α → α → BinaryDistance)

/-- The parent recorded in an entry of `onlineCore ys` is a request of `ys`. -/
theorem onlineCore_parent_mem {ys : List α} {s : State α} (hs : onlineCore ys = some s)
    {p : Entry α} (hp : p ∈ s.entries) {a : α} {k : ℕ} (hpa : p.parent = some (a, k)) :
    a ∈ ys := by
  classical
  obtain ⟨ds, h⟩ := onlineCore_runs hs
  rcases h.hierarchy.2.2 p hp with rfl | ⟨q, hq, j, he, -⟩
  · simp [Entry.root] at hpa
  · have hpar : p.parent = some (q.point, q.age) := (congrArg Entry.parent he).trans rfl
    rw [hpar] at hpa
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj hpa)
    exact onlineCore_entry_mem hs hq

/-- The row and the probes of the step that receives `x` after `ys`, for every oracle: the row
distances are below `2 ^ B`, and every probed exponent `j` satisfies `|j| ≤ 2B`, so that
`binaryScale j` is at most `2 ^ (4B)` and the two cross products of the probe are below
`2 ^ (5B)`. -/
theorem step_row_operands {ys : List α} {s : State α} (hs : onlineCore ys = some s) (x : α) :
    let B := pairWidth d (ys ++ [x])
    let w := rowWidth d x s.entries
    w ≤ B ∧ ∀ p ∈ s.entries, (d p.point x).num < 2 ^ B ∧ (d p.point x).den < 2 ^ B ∧
      ∀ j ∈ roundCandidates w, j.natAbs ≤ 2 * B ∧
        (binaryScale j).num ≤ 2 ^ (4 * B) ∧ (binaryScale j).den ≤ 2 ^ (4 * B) ∧
        (d p.point x).num * (binaryScale j).den < 2 ^ (5 * B) ∧
        (binaryScale j).num * (d p.point x).den < 2 ^ (5 * B) := by
  classical
  intro B w
  have hrow (p : Entry α) (hp : p ∈ s.entries) : (d p.point x).width ≤ B :=
    width_le_pairWidth (List.mem_append_left _ (onlineCore_entry_mem hs hp))
      (List.mem_append_right _ List.mem_cons_self)
  have hw : w ≤ B := rowWidth_le hrow
  refine ⟨hw, fun p hp => ?_⟩
  obtain ⟨hn, hd⟩ := BinaryDistance.lt_of_width (hrow p hp)
  refine ⟨hn, hd, fun j hj => ?_⟩
  have hj' : j.natAbs ≤ 2 * B := (candidate_exponent_bound hj).trans (by omega)
  obtain ⟨hu, hv⟩ := binaryScale_size hj'
  have he : 2 ^ (5 * B) = 2 ^ B * 2 ^ (4 * B) := by rw [← pow_add]; congr 1; omega
  have he' : 2 ^ (5 * B) = 2 ^ (4 * B) * 2 ^ B := by rw [← pow_add]; congr 1; omega
  refine ⟨hj', hu, hv, ?_, ?_⟩
  · rw [he]
    exact Nat.mul_lt_mul_of_lt_of_le hn hv (Nat.pow_pos (by decide))
  · rw [he']
    exact Nat.mul_lt_mul_of_le_of_lt hu hd (Nat.pow_pos (by decide))

/-- The side test of the step that receives `x` after `ys`, for every oracle. Let `p` be an
entry of the state with parent `(a, _)`; the center selected by the scan is such an entry
(`binaryInsert_center`). Then `a` and `p.point` are earlier requests, so the operands
`d a p.point` and `d a x` of `(d a p.point).le (d a x)` have widths at most `B`, and its cross
products are below `2 ^ (2B)`. -/
theorem step_side_operands {ys : List α} {s : State α} (hs : onlineCore ys = some s) (x : α)
    {p : Entry α} (hp : p ∈ s.entries) {a : α} {k : ℕ} (hpa : p.parent = some (a, k)) :
    let B := pairWidth d (ys ++ [x])
    (d a p.point).width ≤ B ∧ (d a x).width ≤ B ∧
      (d a p.point).num * (d a x).den < 2 ^ (2 * B) ∧
      (d a x).num * (d a p.point).den < 2 ^ (2 * B) := by
  classical
  intro B
  have ha : a ∈ ys ++ [x] := List.mem_append_left _ (onlineCore_parent_mem hs hp hpa)
  have h₁ : (d a p.point).width ≤ B :=
    width_le_pairWidth ha (List.mem_append_left _ (onlineCore_entry_mem hs hp))
  have h₂ : (d a x).width ≤ B :=
    width_le_pairWidth ha (List.mem_append_right _ List.mem_cons_self)
  obtain ⟨hn₁, hd₁⟩ := BinaryDistance.lt_of_width h₁
  obtain ⟨hn₂, hd₂⟩ := BinaryDistance.lt_of_width h₂
  have he : 2 ^ (2 * B) = 2 ^ B * 2 ^ B := by rw [← pow_add]; congr 1; omega
  rw [he]
  exact ⟨h₁, h₂, Nat.mul_lt_mul'' hn₁ hd₂, Nat.mul_lt_mul'' hn₂ hd₁⟩

variable (hval : ∀ a b, ((d a b).value : ℝ) = dist a b) (hden : ∀ a b, 0 < (d a b).den)

include hval hden

/-- For an exact oracle, every birth in `onlineCore ys` is at most `2 * pairWidth d ys + 1` in
absolute value: it is `j - 1` for the level `j` of a distance between two requests of `ys`. -/
theorem onlineCore_birth_abs {ys : List α} {s : State α} (hs : onlineCore ys = some s)
    {p : Entry α} (hp : p ∈ s.entries) {k : ℤ} (hk : p.birth = k) :
    k.natAbs ≤ 2 * pairWidth d ys + 1 := by
  classical
  obtain ⟨ds, h⟩ := onlineCore_runs hs
  rcases h.hierarchy.2.2 p hp with rfl | ⟨q, hq, j, -, hbirth, -, -, hlo, hhi, -⟩
  · simp [Entry.root] at hk
  · rw [hbirth] at hk
    have hkj : j - 1 = k := WithTop.coe_inj.mp hk
    let D := d q.point p.point
    have hw : D.width ≤ pairWidth d ys :=
      width_le_pairWidth (onlineCore_entry_mem hs hq) (onlineCore_entry_mem hs hp)
    have hfit := BinaryDistance.fits_of_width hw (hden _ _)
    have hpos : 0 < dist q.point p.point := (scale_pos _).trans hlo
    have hv : (D.value : ℝ) = dist q.point p.point := hval _ _
    have hnum : 1 ≤ D.num := by
      rcases Nat.eq_zero_or_pos D.num with h0 | h0
      · have he := (distance_num_eq_zero_iff d hval hden q.point p.point).mp h0
        rw [he, dist_self] at hpos
        exact (lt_irrefl _ hpos).elim
      · exact h0
    obtain ⟨ha, hb⟩ := binary_ratio_bounds hnum hfit.1 hfit.2.1 hfit.2.2
    have hp' : 0 < (D.value : ℝ) := hv ▸ hpos
    have hbounds := roundUp_bounds hp' (by simpa [BinaryDistance.value] using ha)
      (by simpa [BinaryDistance.value] using hb)
    have hround : roundUp (D.value : ℝ) hp' = j := by
      have h₁ := (roundUp_le_iff _ hp' j).mpr (hv ▸ hhi)
      have h₂ : ¬ roundUp (D.value : ℝ) hp' ≤ j - 1 := by
        rw [roundUp_le_iff, hv, not_le]
        exact hlo
      omega
    rw [hround] at hbounds
    omega

/-- For an exact oracle, the tokens of the keys of `onlineCore ys` have sides in `{-1, 0, 1}`,
levels at most `2 * pairWidth d ys + 1` in absolute value, and ages below the number of
entries. -/
theorem onlineCore_token_abs {ys : List α} {s : State α} (hs : onlineCore ys = some s)
    {p : Entry α} (hp : p ∈ s.entries) {t : OrderToken} (ht : t ∈ p.key) :
    (ofLex t).1.natAbs ≤ 1 ∧ (ofLex (ofLex t).2).1.natAbs ≤ 2 * pairWidth d ys + 1 ∧
      tokenAge t < s.entries.length := by
  classical
  obtain ⟨ds, h⟩ := onlineCore_runs hs
  rw [Entry.key, List.mem_append] at ht
  rcases ht with ht | ht
  · obtain ⟨q, hq, r, k, hk, rfl⟩ := h.address_tokens hp ht
    have hb := onlineCore_birth_abs d hval hden hs hq hk
    have ha := h.hierarchy.2.1 q hq
    cases r <;> simp [branchToken, orderToken, tokenAge, hb, ha]
  · obtain rfl := List.mem_singleton.mp ht
    have hpos := h.hierarchy.2.1 p hp
    simp only [terminalToken, orderToken, tokenAge, ofLex_toLex, Int.natAbs_zero]
    omega

/-- The levels and ages of the step that receives `x` after `ys`, for an exact oracle, with
`B = pairWidth d (ys ++ [x])`: the births compared by `Entry.At` and the tokens of the keys of
the state are bounded as in `onlineCore_token_abs`; if the root makes an offer, the center `c`
selected by the scan is an entry, its level is at most `2B` and the new level `c.level - 1` at
most `2B + 1` in absolute value, and every token of the key of the new entry has side in
`{-1, 0, 1}`, level at most `2B + 1` in absolute value, and age at most the number of
entries. -/
theorem step_key_operands {ys : List α} {s : State α} (hs : onlineCore ys = some s) (x : α) :
    let B := pairWidth d (ys ++ [x])
    (∀ p ∈ s.entries, (∀ k : ℤ, p.birth = k → k.natAbs ≤ 2 * B + 1) ∧ p.age < s.entries.length ∧
      ∀ t ∈ p.key, (ofLex t).1.natAbs ≤ 1 ∧ (ofLex (ofLex t).2).1.natAbs ≤ 2 * B + 1 ∧
        tokenAge t < s.entries.length) ∧
    ∀ start, binaryOffer d x (rowWidth d x s.entries) (Entry.root s.first) = some start →
      let c := scanBinary d x (rowWidth d x s.entries) s.entries start
      c.center ∈ s.entries ∧ c.level.natAbs ≤ 2 * B ∧ (c.level - 1).natAbs ≤ 2 * B + 1 ∧
        ∀ t ∈ (binaryChild d c.center x s.entries.length (c.level - 1)).key,
          (ofLex t).1.natAbs ≤ 1 ∧ (ofLex (ofLex t).2).1.natAbs ≤ 2 * B + 1 ∧
            tokenAge t ≤ s.entries.length := by
  classical
  intro B
  obtain ⟨ds, h⟩ := onlineCore_runs hs
  have hmono : pairWidth d ys ≤ B := pairWidth_mono (List.subset_append_left _ _)
  have hstate (p : Entry α) (hp : p ∈ s.entries) (t : OrderToken) (ht : t ∈ p.key) :
      (ofLex t).1.natAbs ≤ 1 ∧ (ofLex (ofLex t).2).1.natAbs ≤ 2 * B + 1 ∧
        tokenAge t < s.entries.length := by
    obtain ⟨h₁, h₂, h₃⟩ := onlineCore_token_abs d hval hden hs hp ht
    exact ⟨h₁, h₂.trans (by omega), h₃⟩
  refine ⟨fun p hp => ⟨fun k hk => (onlineCore_birth_abs d hval hden hs hp hk).trans (by omega),
    h.hierarchy.2.1 p hp, hstate p hp⟩, fun start hstart => ?_⟩
  intro c
  obtain ⟨hc, hl⟩ := binaryInsert_center hstart
  have hw : rowWidth d x s.entries ≤ B := (step_row_operands d hs x).1
  have hl' : c.level.natAbs ≤ 2 * B := (candidate_exponent_bound hl).trans (by omega)
  refine ⟨hc, hl', by omega, fun t ht => ?_⟩
  obtain ⟨r, hr⟩ := binaryChild_address d c.center x s.entries.length (c.level - 1)
  rw [Entry.key, hr, List.mem_append, List.mem_append] at ht
  rcases ht with (ht | ht) | ht
  · obtain ⟨h₁, h₂, h₃⟩ := hstate c.center hc t (List.mem_append_left _ ht)
    exact ⟨h₁, h₂, h₃.le⟩
  · obtain rfl := List.mem_singleton.mp ht
    cases r <;> simp [branchToken, orderToken, tokenAge] <;> omega
  · obtain rfl := List.mem_singleton.mp ht
    simp [terminalToken, orderToken, tokenAge]

omit hval hden in
/-- The zero tests of the output after the step that receives `x` after `ys` read distances
between requests received so far: the tour of the new state and the arrivals `ys ++ [x]`. -/
theorem output_operands {ys : List α} {x : α} {t : State α} (ht : onlineCore (ys ++ [x]) = some t)
    {p y : α} (hp : p ∈ t.tour) (hy : y ∈ ys ++ [x]) :
    (d p y).num < 2 ^ pairWidth d (ys ++ [x]) ∧ (d p y).den < 2 ^ pairWidth d (ys ++ [x]) := by
  classical
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  exact BinaryDistance.lt_of_width (width_le_pairWidth (onlineCore_entry_mem ht hq) hy)

/-- Every operand of every arithmetic operation of arrival `i` fits the word size of its charge
in `arrivalCells`, for an exact oracle. Let `s = onlineCore (xs.take i)` be the state before the
step, `x = xs[i]`, `w = rowWidth d x s.entries` the search range, and
`B = pairWidth d (xs.take (i + 1))`; the word operations are priced for ages and counters at most
`i + 1`. Then:
1. the state has at most `i` entries, so that its ages are below `i`, and `w ≤ B`, so that the
   candidates `j = k - 2w` with `k ≤ 4w` are built from integers at most `4B`;
2. the row distances `d p.point x`, read by `rowWidth`, `binaryRepeated` and the probes, are
   below `2 ^ B`;
3. every candidate exponent `j ∈ roundCandidates w` satisfies `|j| ≤ 2B`, `binaryScale j` is at
   most `2 ^ (4B)`, and the two cross products of its probe are below `2 ^ (5B)`;
4. the births compared by `Entry.At` are at most `2B + 1` in absolute value, the ages compared
   by `Offer.preferred` are below the number of entries, and the tokens of the keys of the state
   have sides in `{-1, 0, 1}`, levels at most `2B + 1` in absolute value, and ages below the
   number of entries;
5. if the root makes an offer `start`, the center `c` selected by the scan is an entry and its
   level is at most `2B` in absolute value; if `c` has a parent `(a, _)`, the operands
   `d a c.point` and `d a x` of the side test `(d a c.point).le (d a x)` are below `2 ^ B` and
   its two cross products are below `2 ^ (2B)`; and the tokens of the key of the new entry have
   sides in `{-1, 0, 1}`, levels at most `2B + 1` in absolute value, and ages at most the number
   of entries;
6. the zero tests of the output after the step read distances below `2 ^ B`. -/
theorem step_operands (xs : List α) (i : Fin xs.length) {s : State α}
    (hs : onlineCore (xs.take i.val) = some s) :
    let x := xs[i]
    let B := pairWidth d (xs.take (i.val + 1))
    let w := rowWidth d x s.entries
    (s.entries.length ≤ i.val ∧ w ≤ B) ∧
    (∀ p ∈ s.entries, (d p.point x).num < 2 ^ B ∧ (d p.point x).den < 2 ^ B) ∧
    (∀ p ∈ s.entries, ∀ j ∈ roundCandidates w, j.natAbs ≤ 2 * B ∧
      (binaryScale j).num ≤ 2 ^ (4 * B) ∧ (binaryScale j).den ≤ 2 ^ (4 * B) ∧
      (d p.point x).num * (binaryScale j).den < 2 ^ (5 * B) ∧
      (binaryScale j).num * (d p.point x).den < 2 ^ (5 * B)) ∧
    (∀ p ∈ s.entries, (∀ k : ℤ, p.birth = k → k.natAbs ≤ 2 * B + 1) ∧ p.age < s.entries.length ∧
      ∀ t ∈ p.key, (ofLex t).1.natAbs ≤ 1 ∧ (ofLex (ofLex t).2).1.natAbs ≤ 2 * B + 1 ∧
        tokenAge t < s.entries.length) ∧
    (∀ start, binaryOffer d x w (Entry.root s.first) = some start →
      let c := scanBinary d x w s.entries start
      c.center ∈ s.entries ∧ c.level.natAbs ≤ 2 * B ∧
      (∀ a k, c.center.parent = some (a, k) →
        ((d a c.center.point).num < 2 ^ B ∧ (d a c.center.point).den < 2 ^ B) ∧
        ((d a x).num < 2 ^ B ∧ (d a x).den < 2 ^ B) ∧
        (d a c.center.point).num * (d a x).den < 2 ^ (2 * B) ∧
        (d a x).num * (d a c.center.point).den < 2 ^ (2 * B)) ∧
      ∀ t ∈ (binaryChild d c.center x s.entries.length (c.level - 1)).key,
        (ofLex t).1.natAbs ≤ 1 ∧ (ofLex (ofLex t).2).1.natAbs ≤ 2 * B + 1 ∧
          tokenAge t ≤ s.entries.length) ∧
    (∀ t, onlineCore (xs.take (i.val + 1)) = some t → ∀ p ∈ t.tour, ∀ y ∈ xs.take (i.val + 1),
      (d p y).num < 2 ^ B ∧ (d p y).den < 2 ^ B) := by
  classical
  intro x B w
  have hsplit : xs.take i.val ++ [x] = xs.take (i.val + 1) := List.take_append_getElem i.isLt
  have hB : pairWidth d (xs.take i.val ++ [x]) = B := by rw [hsplit]
  have hlen : s.entries.length ≤ i.val :=
    (onlineCore_entry_length_le hs).trans (by simp [List.length_take])
  have hrow := step_row_operands d hs x
  have hkey := step_key_operands d hval hden hs x
  simp only [hB] at hrow hkey
  refine ⟨⟨hlen, hrow.1⟩, fun p hp => ⟨(hrow.2 p hp).1, (hrow.2 p hp).2.1⟩,
    fun p hp => (hrow.2 p hp).2.2, hkey.1, fun start hstart => ?_, fun t ht p hp y hy => ?_⟩
  · obtain ⟨hc, hl, -, htok⟩ := hkey.2 start hstart
    refine ⟨hc, hl, fun a k hpa => ?_, htok⟩
    have hside := step_side_operands d hs x hc hpa
    simp only [hB] at hside
    exact ⟨BinaryDistance.lt_of_width hside.1, BinaryDistance.lt_of_width hside.2.1,
      hside.2.2.1, hside.2.2.2⟩
  · rw [← hsplit] at ht hy
    have hout := output_operands d ht hp hy
    simp only [hB] at hout
    exact hout

end Operands

/-- One constant works for every metric and arrival prefix. The same prefix function
is implemented by exact binary arithmetic (`adaptiveBinaryTour`), whose operations on the
arrivals `xs`, counted step by step along the implementation and including writing out the tour
after each arrival (`adaptivePrefixWork`), cost at most `xs.length * updatePolynomial xs.length B`
bit cells when all distances between requests of `xs` have width at most `B`. The operands of
each step fit the word size at which it is charged (`step_operands`). -/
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
