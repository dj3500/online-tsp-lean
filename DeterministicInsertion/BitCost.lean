module

public import DeterministicInsertion.Online

/-!
# A polynomial binary work bound

The arithmetic cost model counts schoolbook bit cells and linear passes over words.
An addition uses one carry cell per bit. A multiplication uses one shifted addition
per multiplier bit. This is a bound for an implementation of the rule, not a timing
claim about a particular Lean compiler or arbitrary code supplied as a distance oracle.
Distance lookups and point labels are opaque: reading `d a b` is free, but every operation on
its numerator or denominator is charged.

## Prices

The prices depend on a word size `B` and on a bound `n + 1` for ages and counters. Each price
bounds the schoolbook cost of an operation whose operands have the sizes below. For an exact
oracle, `step_operands` (in `AdaptiveBinary`) certifies these sizes for every operation of a
step, with `n` the number of earlier arrivals and `B` the largest width of a distance between
the requests received so far.
* A *probe* `(d p.point x).le (binaryScale j)` with `|j| ≤ 2B` and `d p.point x` below `2 ^ B`
  forms `3 ^ |j|` and `2 ^ |j|` (at most `4B` multiplications, with values at most `2 ^ (4B)`),
  the two cross products, which are below `2 ^ (5B)`, and compares them. It costs at most
  `probeCells B`: `4B + 2` multiplications of words of at most `5B + 1` bits, each followed by
  one pass over a word, and a final comparison.
* A *multiplication* of two words of at most `B` bits (the cross products of the side test of
  `binaryChild`) costs `mulCells B B ≤ mulCells (5B + 1) (5B + 1)` (`mulCells_mono`).
* Every other *word operation* (a comparison, a zero test, the bit length of a word, a
  subtraction or negation, the copy of a component of an order token, a cell of a list or a
  record, the increment of a counter) acts on integers of absolute value below
  `2 ^ (n + 5B + 1)`: words below `2 ^ B`, cross products below `2 ^ (2B)`, levels at most
  `2B + 1`, candidates built from integers at most `4B`, and ages and counters at most `n + 1`.
  It costs at most `n + 5B + 2` cells.

Arithmetic is priced by this schoolbook model, whatever the implementation of the Lean runtime:
`Nat.size` is one pass over a word, and `binaryScale j` is formed by repeated multiplication.

## Counts

`repeatedTests`, `candidateOps`, `binaryProbes`, `offerOps`, `scanOps`, `childMuls`,
`childOps`, `orderCells` and `expandOps` follow the code of `binaryRepeated`, of `binaryInsert`
(through `binaryOffer`, `roundBinary`, `roundCandidates`, `scanBinary`, `binaryChild`,
`Entry.key`, `Entry.before` and `List.orderedInsert`) and of `distanceExpand`, with Lean's strict
evaluation. Every arithmetic operation, every cell of a list that the code builds, and every
record of an offer, an entry or a state is charged; pattern matching, pairs and `Option` wrappers
are not. Each test of a decision procedure is charged the largest number of comparisons that it
can make (eight comparisons of components for a pair of order tokens examined by
`List.decidableLex` with `Prod.Lex`, three for `Offer.preferred`).
`distinctUpdateCells` prices one call of `binaryInsert`, and `Runs.distinctUpdateCells_le`
bounds it without any assumption on the oracle `d`. The count of a whole step and the bound
`updateWork` of a step are in `AdaptiveBinary` (`stepCells`, `stepCells_le`).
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

/-- The cells of `mulWord w k`: the schoolbook product of a multiplicand of `w` bits and a
multiplier of `k` bits, one shifted addition per multiplier bit. -/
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

@[gcongr] theorem mulCells_mono {w w' k k' : ℕ} (hw : w ≤ w') (hk : k ≤ k') :
    mulCells w k ≤ mulCells w' k' := by
  have h₁ (k : ℕ) : mulCells w k ≤ mulCells w' k := by
    induction k with
    | zero => rfl
    | succ k ih => simp only [mulCells]; omega
  have h₂ (m : ℕ) : mulCells w' k ≤ mulCells w' (k + m) := by
    induction m with
    | zero => rfl
    | succ m ih => rw [← Nat.add_assoc, mulCells]; omega
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  exact (h₁ k).trans (h₂ m)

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

/-- Every token of an address is the branch token of an entry of the state: its level is the
birth of that entry, negated on the left, and its age is the age of that entry. -/
theorem Runs.address_tokens {α : Type*} [MetricSpace α] {xs : List α} {s : State α}
    (h : Runs xs s) {p : Entry α} (hp : p ∈ s.entries) {t : OrderToken} (ht : t ∈ p.address) :
    ∃ q ∈ s.entries, ∃ (r : Bool) (k : ℤ), q.birth = k ∧ t = branchToken r k q.age := by
  induction h generalizing p with
  | first x =>
    rw [List.mem_singleton.mp hp] at ht
    exact (List.not_mem_nil ht).elim
  | @next xs s x hs hx ih =>
    have hsub (q : Entry α) (hq : q ∈ s.entries) : q ∈ (s.insert x hx).entries :=
      (State.mem_insert hx).mpr (Or.inr hq)
    rcases (State.mem_insert hx).mp hp with rfl | hp
    · let c := s.select x hx
      change t ∈ c.center.address ++ branchKey (s.newEntry x hx).right (c.level - 1)
        s.entries.length at ht
      rcases List.mem_append.mp ht with ht | ht
      · obtain ⟨q, hq, r, k, hk, rfl⟩ := ih (s.select_spec x hx).1 ht
        exact ⟨q, hsub q hq, r, k, hk, rfl⟩
      · exact ⟨s.newEntry x hx, (State.mem_insert hx).mpr (Or.inl rfl), _, c.level - 1, rfl,
          List.mem_singleton.mp ht⟩
    · obtain ⟨q, hq, r, k, hk, rfl⟩ := ih hp ht
      exact ⟨q, hsub q hq, r, k, hk, rfl⟩

/-- Tokens compared by the lexicographic comparison of `l` and `r`: it stops after the first
pair of different tokens, or at the end of `l` or `r`. -/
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

/-- Word operations of `l.orderedInsert Entry.before p`, which stops at the first entry `q` with
`p.before q`. For each entry `q` examined: one step of the insertion; the keys `p.key` and
`q.key`, formed by `Entry.key` by copying the address and appending the terminal token (three
word operations per token); and their comparison by `List.decidableLex`, which examines
`lexCells p.key q.key` pairs of tokens. For each examined pair `(a, b)` it tests `a < b` and, if
that fails, `a = b`; on `ℤ ×ₗ (ℤ ×ₗ ℕ)` the first test makes at most five comparisons of
components (`Prod.Lex` decides `a.1 < b.1 ∨ a.1 = b.1 ∧ a.2 < b.2`) and the second at most
three, eight word operations in all. -/
def orderCells {α : Type*} (p : Entry α) : List (Entry α) → ℕ
  | [] => 0
  | q :: r => 1 + 3 * (p.key.length + q.key.length) + 8 * lexCells p.key q.key +
      (if p.before q then 0 else orderCells p r)

theorem orderCells_le {α : Type*} (p : Entry α) (l : List (Entry α)) {K : ℕ}
    (hK : ∀ q ∈ l, q.key.length ≤ K) :
    orderCells p l ≤ l.length * (1 + 11 * p.key.length + 3 * K) := by
  induction l with
  | nil => simp [orderCells]
  | cons q l ih =>
    have h := lexCells_le p.key q.key
    have hq := hK q List.mem_cons_self
    have ih' := ih fun r hr => hK r (List.mem_cons_of_mem _ hr)
    rw [orderCells, List.length_cons, Nat.add_mul, one_mul]
    split <;> omega

theorem Runs.key_length_le {α : Type*} [MetricSpace α] {xs : List α} {s : State α}
    (h : Runs xs s) {p : Entry α} (hp : p ∈ s.entries) : p.key.length ≤ s.entries.length := by
  have ha := h.address_length_le_age hp
  have hb := h.hierarchy.2.1 p hp
  simp only [Entry.key, List.length_append, List.length_singleton]
  omega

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

/-- The price of one probe at word size `B` (see the module documentation). -/
def probeCells (B : ℕ) : ℕ :=
  (4 * B + 2) * (mulCells (5 * B + 1) (5 * B + 1) + 5 * B + 2) + 5 * B + 2

theorem probeCells_mono {B C : ℕ} (h : B ≤ C) : probeCells B ≤ probeCells C := by
  unfold probeCells
  gcongr

/-- A bound for the cells counted for one arrival after `n` earlier arrivals, at word size
`B`: the step and the output of the tour after it make at most `(n + 1) * (4B + 1)` probes,
`20 * (n + 2) ^ 2 + 4 * (n + 1) * (4B + 1)` word operations (the second term builds the lists of
candidate levels of the searches, `candidateOps`), and the two multiplications of a side test
(`stepCells_le` and `arrivalCells_le` in `AdaptiveBinary`). -/
def updateWork (n B : ℕ) : ℕ :=
  (n + 1) * (4 * B + 1) * probeCells B +
    (20 * (n + 2) ^ 2 + 4 * (n + 1) * (4 * B + 1)) * (n + 5 * B + 2) +
    2 * mulCells (5 * B + 1) (5 * B + 1)

/-- `updateWork n B` with `mulCells` replaced by its bound `mulCells_bound`
(`updateWork_polynomial`); it is `O(n ^ 3 + n * B ^ 4)`. -/
def updatePolynomial (n B : ℕ) : ℕ :=
  (n + 1) * (4 * B + 1) *
    ((4 * B + 2) * ((5 * B + 1) * (10 * B + 2) + 5 * B + 2) + 5 * B + 2) +
    (20 * (n + 2) ^ 2 + 4 * (n + 1) * (4 * B + 1)) * (n + 5 * B + 2) +
    2 * ((5 * B + 1) * (10 * B + 2))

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

section Counts

variable {α : Type*}

/-- Elements examined by a search that stops at the first element passing `test`, as
`List.any` and `List.find?` do. -/
def searchSteps {β : Type*} (test : β → Bool) : List β → ℕ
  | [] => 0
  | a :: l => 1 + if test a then 0 else searchSteps test l

theorem searchSteps_le {β : Type*} (test : β → Bool) (l : List β) :
    searchSteps test l ≤ l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [searchSteps, List.length_cons]
    split <;> omega

/-- Zero tests of `binaryRepeated d s x`, one for each entry examined by `List.any`. -/
def repeatedTests (d : α → α → BinaryDistance) (s : State α) (x : α) : ℕ :=
  searchSteps (fun p : Entry α => (d p.point x).num == 0) s.entries

theorem repeatedTests_le (d : α → α → BinaryDistance) (s : State α) (x : α) :
    repeatedTests d s x ≤ s.entries.length :=
  searchSteps_le _ _

/-- Word operations of `binaryOffer d x B p` besides its search: when the search of
`roundBinary` returns a level `j`, the test `p.At j` and the record `⟨j, p⟩` of the offer. -/
def offerOps (d : α → α → BinaryDistance) (x : α) (B : ℕ) (p : Entry α) : ℕ :=
  match roundBinary (d p.point x) B with
  | none => 0
  | some _ => 2

theorem offerOps_le (d : α → α → BinaryDistance) (x : α) (B : ℕ) (p : Entry α) :
    offerOps d x B p ≤ 2 := by
  unfold offerOps
  split <;> omega

/-- Word operations of `scanBinary d x B ps best` besides the searches of `roundBinary`: the
offer of each entry (`offerOps`) and, for each offer made, the test `c.preferred best`, which
compares the levels and then possibly the ages (at most three comparisons). -/
def scanOps (d : α → α → BinaryDistance) (x : α) (B : ℕ) : List (Entry α) → Offer α → ℕ
  | [], _ => 0
  | p :: ps, best =>
    offerOps d x B p +
      match binaryOffer d x B p with
      | none => scanOps d x B ps best
      | some c => 3 + scanOps d x B ps (if c.preferred best then c else best)

theorem scanOps_le (d : α → α → BinaryDistance) (x : α) (B : ℕ) (ps : List (Entry α))
    (best : Offer α) : scanOps d x B ps best ≤ 5 * ps.length := by
  induction ps generalizing best with
  | nil => simp [scanOps]
  | cons p ps ih =>
    have h := offerOps_le d x B p
    rw [scanOps, List.length_cons]
    split
    · have := ih best
      omega
    · rename_i c _
      calc
        _ ≤ 2 + (3 + 5 * ps.length) :=
          Nat.add_le_add h (Nat.add_le_add_left (ih (if c.preferred best then c else best)) 3)
        _ = 5 * (ps.length + 1) := by ring

/-- Word operations that build the list `roundCandidates w` searched by one call of
`roundBinary`. The whole list is built before the search: per candidate one cell of
`List.range`, the subtraction `i - 2w` with the product `2w`, and one cell of `List.map`. -/
def candidateOps (w : ℕ) : ℕ := 4 * (4 * w + 1)

/-- Multiplications of `binaryChild d p x age j`: when `p` has a parent `(a, _)`, the side test
`(d a p.point).le (d a x)` forms two cross products. -/
def childMuls (p : Entry α) : ℕ :=
  match p.parent with
  | none => 0
  | some _ => 2

theorem childMuls_le (p : Entry α) : childMuls p ≤ 2 := by
  unfold childMuls
  split <;> omega

/-- Other word operations of `binaryChild d p x age j`: when `p` has a parent, the comparison
of the two cross products and possibly the negation of `p.right`; then the copy of the address
of `p` and the new branch token, three components per token (`j` is negated on the left). -/
def childOps (p : Entry α) : ℕ :=
  (match p.parent with
    | none => 0
    | some _ => 2) + 3 * (p.address.length + 1)

theorem childOps_le (p : Entry α) : childOps p ≤ 2 + 3 * (p.address.length + 1) := by
  unfold childOps
  split <;> omega

/-- Bit cells of `binaryInsert d w s x`, which receives a point `x` with no zero distance to
the state and searches the levels `roundCandidates w`, priced at word size `B` and with ages
and counters at most `n + 1` (see the module documentation). If the root makes no offer (which
never happens for an exact oracle, `binaryInsert_eq`), the call stops after the search of the
root: the record `Entry.root s.first`, its candidate list (`candidateOps`), its probes and its
offer. Otherwise it makes the searches of the root (for the offer `start`) and of every entry of
the scan: their candidate lists, their probes (`binaryProbes`), their offers and the `preferred`
tests of the scan (`offerOps`, `scanOps`); then the side test of the selected center `c`
(`childMuls`, `childOps`), the traversal of the entries that computes the age
`s.entries.length`, the level `c.level - 1`, the records of the root, of the new entry and of the
new state, and the key comparisons of `List.orderedInsert` (`orderCells`). -/
def distinctUpdateCells (d : α → α → BinaryDistance) (n B w : ℕ) (s : State α) (x : α) : ℕ :=
  match binaryOffer d x w (Entry.root s.first) with
  | none =>
    roundProbes (fun j => (d s.first x).le (binaryScale j)) (roundCandidates w) * probeCells B +
      (1 + candidateOps w + offerOps d x w (Entry.root s.first)) * (n + 5 * B + 2)
  | some start =>
    let c := scanBinary d x w s.entries start
    binaryProbes d w s x * probeCells B + childMuls c.center * mulCells (5 * B + 1) (5 * B + 1) +
      ((s.entries.length + 1) * candidateOps w + offerOps d x w (Entry.root s.first) +
        scanOps d x w s.entries start + s.entries.length + 4 + childOps c.center +
        orderCells (binaryChild d c.center x s.entries.length (c.level - 1)) s.entries) *
        (n + 5 * B + 2)

/-- The cells of a distinct update are bounded for every oracle: the bound uses only the shape
of the state (ages, address lengths) and the search range `w ≤ B`. -/
theorem Runs.distinctUpdateCells_le [MetricSpace α] {xs : List α} {s : State α} (h : Runs xs s)
    (d : α → α → BinaryDistance) {n B w : ℕ} (x : α) (hn : s.entries.length ≤ n) (hw : w ≤ B) :
    distinctUpdateCells d n B w s x ≤
      (n + 1) * (4 * B + 1) * probeCells B +
        (14 * (n + 2) ^ 2 + 4 * (n + 1) * (4 * B + 1)) * (n + 5 * B + 2) +
        2 * mulCells (5 * B + 1) (5 * B + 1) := by
  have hroot := offerOps_le d x w (Entry.root s.first)
  have hcand : candidateOps w ≤ 4 * (4 * B + 1) := by unfold candidateOps; omega
  have hsq : 3 ≤ 14 * (n + 2) ^ 2 := by nlinarith
  unfold distinctUpdateCells
  split
  · have hr := (roundProbes_le_length (fun j => (d s.first x).le (binaryScale j))
      (roundCandidates w)).trans_eq (roundCandidates_length w)
    have h₁ : roundProbes (fun j => (d s.first x).le (binaryScale j)) (roundCandidates w) ≤
        (n + 1) * (4 * B + 1) := hr.trans (by nlinarith)
    have h₂ := Nat.mul_le_mul_right (probeCells B) h₁
    have hc : 1 + candidateOps w + offerOps d x w (Entry.root s.first) ≤
        14 * (n + 2) ^ 2 + 4 * (n + 1) * (4 * B + 1) := by nlinarith
    have h₃ := Nat.mul_le_mul_right (n + 5 * B + 2) hc
    omega
  · rename_i start hstart
    have hc := (binaryInsert_center hstart).1
    let c := scanBinary d x w s.entries start
    let m := s.entries.length
    have hage : c.center.age < m := h.hierarchy.2.1 c.center hc
    have haddr : c.center.address.length ≤ c.center.age := h.address_length_le_age hc
    have hprobe : binaryProbes d w s x ≤ (n + 1) * (4 * B + 1) :=
      (binaryProbes_bound d w s x).trans (Nat.mul_le_mul (by omega) (by omega))
    have hscan := scanOps_le d x w s.entries start
    have hchild := childOps_le c.center
    have horder := orderCells_le (binaryChild d c.center x m (c.level - 1)) s.entries
      (fun q hq => h.key_length_le hq)
    rw [binaryChild_key_length] at horder
    have horder' : orderCells (binaryChild d c.center x m (c.level - 1)) s.entries ≤
        n * (1 + 11 * (n + 1) + 3 * n) :=
      horder.trans (Nat.mul_le_mul hn (by omega))
    have hcands : (m + 1) * candidateOps w ≤ 4 * (n + 1) * (4 * B + 1) := by
      calc
        _ ≤ (n + 1) * (4 * (4 * B + 1)) := Nat.mul_le_mul (by omega) hcand
        _ = _ := by ring
    have hops : (m + 1) * candidateOps w + offerOps d x w (Entry.root s.first) +
        scanOps d x w s.entries start + m + 4 + childOps c.center +
        orderCells (binaryChild d c.center x m (c.level - 1)) s.entries ≤
        14 * (n + 2) ^ 2 + 4 * (n + 1) * (4 * B + 1) := by
      have hm : 5 * m ≤ 5 * n := by omega
      have hm' : 3 * (c.center.address.length + 1) ≤ 3 * n := by omega
      nlinarith
    have h₁ := Nat.mul_le_mul_right (probeCells B) hprobe
    have h₂ := Nat.mul_le_mul_right (mulCells (5 * B + 1) (5 * B + 1)) (childMuls_le c.center)
    have h₃ := Nat.mul_le_mul_right (n + 5 * B + 2) hops
    change binaryProbes d w s x * probeCells B +
      childMuls c.center * mulCells (5 * B + 1) (5 * B + 1) +
      ((m + 1) * candidateOps w + offerOps d x w (Entry.root s.first) +
        scanOps d x w s.entries start + m + 4 + childOps c.center +
        orderCells (binaryChild d c.center x m (c.level - 1)) s.entries) *
        (n + 5 * B + 2) ≤ _
    omega

/-- Word operations of writing out `distanceExpand d arrivals word`, where `word` is the tour
`s.tour` of a state: for each point `p` of `word`, its cell of the map `State.tour`, one step of
the traversal and one zero test per arrival; for each arrival at distance zero from `p`, one
increment of the counter, one cell of `List.replicate` and one cell copied by the concatenation
of `List.flatMap`. -/
def expandOps (d : α → α → BinaryDistance) (arrivals word : List α) : ℕ :=
  (word.map fun p => 2 + arrivals.length + 3 * arrivals.countP fun y => (d p y).num == 0).sum

theorem expandOps_le (d : α → α → BinaryDistance) (arrivals word : List α) :
    expandOps d arrivals word ≤ word.length * (2 + 4 * arrivals.length) := by
  unfold expandOps
  induction word with
  | nil => simp
  | cons p word ih =>
    have h : arrivals.countP (fun y => (d p y).num == 0) ≤ arrivals.length :=
      List.countP_le_length
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

end Counts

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

theorem updateWork_le_updateWork {a b B C : ℕ} (hab : a ≤ b) (hBC : B ≤ C) :
    updateWork a B ≤ updateWork b C := by
  unfold updateWork probeCells
  gcongr

end DeterministicInsertion
