module

public import DeterministicInsertion.Extensions.ArrayComplexity
public import DeterministicInsertion.Extensions.ArrayOpsBound

/-!
# The work of the array allocator

`arrayPrefixWork d q n B xs` is the work of the executable allocator `binaryArray d q n` on the
arrivals `xs`, with the contents of the array written out after every arrival. It is a count
along the code (`ArrayOps`):
* the work done once (`setupOps`): `binaryCutoff q`, its comparison with `n`, and, if `n` is not
  below the cutoff, `binaryGrowth n q`;
* if `n` is below the cutoff, the contents `arrivalLayout` after each arrival;
* otherwise, for each arrival `i`, the charge `arrayArrivalCells`: the step of the guide
  (`stepCells`, at word size `B` with the prices of `BitCost`, as in `prefixWork`), the rest of
  `binaryStreamStep` (`streamStepOps`), and the contents `layoutWith` of the array after the
  arrival (`StreamState.layoutWithOps`).

The operations of `ArrayOps` are priced at the word size `K = wordLimit q n B` (`Ops.cells`): a
word operation costs `K + 1` cells, a multiplication `mulCells K K`, a division `divCells K K`.
The operands of the allocator fit this word size when the distances between the requests have
width at most `B` (`ArrayComplexity`).

`arrayPrefixWork_polynomial` bounds the work, for an exact oracle, by `arrayPolynomial q n B`: the
work done once (`setupBound`), the prefix work of the guide `n * updatePolynomial n B`, and `n`
times a bound `arrivalBound q n B` for the operations of one arrival, priced with `Ops.price`,
which charges `wordCells K` for every multiplication and division. For fixed `q` it is a
polynomial in `n` and `B`, of degree `7` in `n` and `4` in `B` (`arrayPolynomial_le`).
-/

@[expose] public section

open Finset
open scoped BigOperators Classical

namespace DeterministicInsertion.Extension

open Ops

/-- The price of a count when every multiplication and every division is charged
`wordCells K = 8 * (K + 1) ^ 2`, which bounds `mulCells K K` and `divCells K K`. -/
def Ops.price (K : ℕ) (a : Ops) : ℕ := a.word * (K + 1) + (a.mul + a.div) * wordCells K

theorem divCells_le_wordCells (K : ℕ) : divCells K K ≤ wordCells K := by
  unfold divCells wordCells
  rw [max_self]
  nlinarith

theorem Ops.cells_le_price (K : ℕ) (a : Ops) : a.cells K ≤ a.price K := by
  unfold Ops.cells Ops.price
  have h₁ := Nat.mul_le_mul_left a.mul (schoolbook_mul_le_wordCells (le_refl K) (le_refl K))
  have h₂ := Nat.mul_le_mul_left a.div (divCells_le_wordCells K)
  rw [Nat.add_mul]
  omega

theorem Ops.price_mono (K : ℕ) {a b : Ops} (h : a ≤ b) : a.price K ≤ b.price K := by
  unfold Ops.price
  have h₁ := Nat.mul_le_mul_right (K + 1) h.1
  have h₂ := Nat.mul_le_mul_right (wordCells K) (Nat.add_le_add h.2.1 h.2.2)
  omega

section Bounds

variable (q n B : ℕ)

/-- A bound for the operations of a placement `read b` (`readOps`) for at most `n` arrivals whose
distances have width at most `B`: the batch has depth at most `depthLimit q n`, and every climb
and every exponent of a slot is at most `ascentLimit (7q) B (depthLimit q n) (2W + 1)`, where
`W = bandWidth n B`. -/
def readBound : Ops :=
  let g := 7 * q
  let H := depthLimit q n
  mults q + words (2 * n + 1) + occupiedBound g n H (ascentLimit g B H (2 * bandWidth n B + 1))

/-- A bound for the operations of the contents `layoutWith` of the array for at most `n`
arrivals: at most `n` batches, each with a reservation (`reservationBound`). -/
def layoutBound : Ops := n • reservationBound (7 * q) q (depthLimit q n) + words (4 * n + 1)

/-- A bound for `streamStepOps` for at most `n` arrivals whose distances have width at most `B`:
the tour, its length and its band (a length of width at most `bandWidth n B`), the list of
arrivals, and the step of the stream state with one placement and one layout. -/
def streamStepBound : Ops :=
  words n + (words (3 * n + 1) + mults (3 * n)) + bandBound (bandWidth n B) +
    (words n + (words (n + 8) + mults q + readBound q n B + layoutBound q n))

/-- A bound for the operations of one arrival besides the step of the guide: the stream step and
the contents of the array after it. -/
def arrivalBound : Ops := streamStepBound q n B + layoutBound q n

/-- The bound of `arrayPrefixWork_polynomial`: the work done once, the contents of the array
below the cutoff, the steps of the guide, and the other operations of the `n` arrivals, priced
at the word size `K = wordLimit q n B`. -/
def arrayPolynomial : ℕ :=
  let K := wordLimit q n B
  (setupBound q n).price K + n * (3 * n * (K + 1)) + n * updatePolynomial n B +
    n * (arrivalBound q n B).price K

end Bounds

/-! The degrees of `arrayPolynomial`. Every size in the bounds is a polynomial with nonnegative
coefficients in `n` and `B`; such a polynomial whose degrees in `n` and `B` are at most `a` and `b`
is at most its value at `n = B = 1` times `(n + 1) ^ a * (B + 1) ^ b`. -/

/-- The word operations of an arrival: degree `4` in `n` and `1` in `B`. -/
theorem arrivalBound_word_le (q n B : ℕ) :
    (arrivalBound q n B).word ≤ (arrivalBound q 1 1).word * (n + 1) ^ 4 * (B + 1) := by
  simp only [arrivalBound, streamStepBound, readBound, layoutBound, occupiedBound,
    Routing.sortedCellsBound, Routing.cellsBound, Routing.layerBound, Routing.ticketsBound,
    Routing.ticketBound, localSlotBound, overflowUsedBound, preferredUsedBound, routeParentBound,
    routeBinBound, copiesBound, depthBound, reservationBound, bandBound, rootCopiesOps, radixOps,
    preferredOps, overflowOps, candidateOps, depthLimit, bandWidth, ascentLimit,
    Ops.add_word, Ops.smul_word, Ops.words_word, Ops.mults_word, Ops.divs_word]
  ring_nf
  omega

/-- The multiplications and divisions of an arrival: degree `4` in `n` and `2` in `B`. -/
theorem arrivalBound_heavy_le (q n B : ℕ) :
    (arrivalBound q n B).mul + (arrivalBound q n B).div ≤
      ((arrivalBound q 1 1).mul + (arrivalBound q 1 1).div) * (n + 1) ^ 4 * (B + 1) ^ 2 := by
  simp only [arrivalBound, streamStepBound, readBound, layoutBound, occupiedBound,
    Routing.sortedCellsBound, Routing.cellsBound, Routing.layerBound, Routing.ticketsBound,
    Routing.ticketBound, localSlotBound, overflowUsedBound, preferredUsedBound, routeParentBound,
    routeBinBound, copiesBound, depthBound, reservationBound, bandBound, rootCopiesOps, radixOps,
    preferredOps, overflowOps, candidateOps, depthLimit, bandWidth, ascentLimit,
    Ops.add_mul, Ops.smul_mul, Ops.words_mul, Ops.mults_mul, Ops.divs_mul,
    Ops.add_div, Ops.smul_div, Ops.words_div, Ops.mults_div, Ops.divs_div]
  ring_nf
  omega

/-- The word size: degree `1` in `n` and in `B`. -/
theorem wordLimit_succ_le (q n B : ℕ) :
    wordLimit q n B + 1 ≤ (wordLimit q 1 1 + 1) * (n + 1) * (B + 1) := by
  simp only [wordLimit, depthLimit, bandWidth, ascentLimit]
  ring_nf
  omega

/-- The bound of one step of the guide: degree `3` in `n` and `4` in `B`. -/
theorem updatePolynomial_le (n B : ℕ) :
    updatePolynomial n B ≤ updatePolynomial 1 1 * (n + 1) ^ 3 * (B + 1) ^ 4 := by
  unfold updatePolynomial
  ring_nf
  omega

/-- The work done once: degree `1` in `n`. -/
theorem setupBound_total_le (q n : ℕ) :
    (setupBound q n).word + (setupBound q n).mul + (setupBound q n).div ≤
      ((setupBound q 1).word + (setupBound q 1).mul + (setupBound q 1).div) * (n + 1) := by
  simp only [setupBound, growthBound, cutoffOps, rootCopiesOps, radixOps, preferredOps, overflowOps,
    Ops.add_mul, Ops.smul_mul, Ops.words_mul, Ops.mults_mul, Ops.divs_mul,
    Ops.add_div, Ops.smul_div, Ops.words_div, Ops.mults_div, Ops.divs_div,
    Ops.add_word, Ops.smul_word, Ops.words_word, Ops.mults_word, Ops.divs_word]
  ring_nf
  omega

/-- The coefficient of `arrayPolynomial_le`. -/
def arrayCoefficient (q : ℕ) : ℕ :=
  let κ := wordLimit q 1 1 + 1
  let s := (setupBound q 1).word + (setupBound q 1).mul + (setupBound q 1).div
  let aw := (arrivalBound q 1 1).word
  let am := (arrivalBound q 1 1).mul + (arrivalBound q 1 1).div
  8 * s * κ ^ 2 + 3 * κ + updatePolynomial 1 1 + aw * κ + 8 * am * κ ^ 2

/-- For fixed `q`, `arrayPolynomial q n B` has degree `7` in `n` and `4` in `B`: the arrivals
contribute `n` times `(K + 1) * O(n⁴ B) + wordCells K * O(n⁴ B²)` with `K = wordLimit q n B` of
degree `1` in `n` and in `B`, that is `O(n⁷ B³ + n⁵ B⁴)`, and the guide `n * updatePolynomial n B`,
that is `O(n⁴ + n² B⁴)`. -/
theorem arrayPolynomial_le (q n B : ℕ) :
    arrayPolynomial q n B ≤ arrayCoefficient q * (n + 1) ^ 7 * (B + 1) ^ 4 := by
  have hK := wordLimit_succ_le q n B
  have hw := arrivalBound_word_le q n B
  have hm := arrivalBound_heavy_le q n B
  have hu := updatePolynomial_le n B
  have hs := setupBound_total_le q n
  unfold arrayPolynomial arrayCoefficient Ops.price wordCells
  dsimp only
  generalize wordLimit q n B + 1 = K₁ at hK ⊢
  generalize wordLimit q 1 1 + 1 = κ at hK ⊢
  generalize (arrivalBound q n B).word = w at hw ⊢
  generalize (arrivalBound q 1 1).word = aw at hw ⊢
  generalize ha : (arrivalBound q n B).mul = a₁ at hm ⊢
  generalize hb : (arrivalBound q n B).div = a₂ at hm ⊢
  generalize (arrivalBound q 1 1).mul + (arrivalBound q 1 1).div = am at hm ⊢
  generalize (setupBound q n).word = s₁ at hs ⊢
  generalize (setupBound q n).mul = s₂ at hs ⊢
  generalize (setupBound q n).div = s₃ at hs ⊢
  generalize (setupBound q 1).word + (setupBound q 1).mul + (setupBound q 1).div = s at hs ⊢
  generalize updatePolynomial n B = u at hu ⊢
  generalize updatePolynomial 1 1 = cu at hu ⊢
  have hN : n ≤ n + 1 := Nat.le_succ n
  have hN1 : 1 ≤ n + 1 := Nat.le_add_left 1 n
  have hM1 : 1 ≤ B + 1 := Nat.le_add_left 1 B
  generalize n + 1 = N at hK hw hm hu hs hN hN1 ⊢
  generalize B + 1 = M at hK hw hm hu hM1 ⊢
  have hK2 : K₁ ^ 2 ≤ κ ^ 2 * N ^ 2 * M ^ 2 :=
    (Nat.pow_le_pow_left hK 2).trans_eq (by ring)
  have hKK : K₁ ≤ 8 * K₁ ^ 2 := by nlinarith
  have e1 : s₁ * K₁ + (s₂ + s₃) * (8 * K₁ ^ 2) ≤ 8 * s * κ ^ 2 * (N ^ 3 * M ^ 2) := by
    calc
      _ ≤ (s₁ + s₂ + s₃) * (8 * K₁ ^ 2) := by nlinarith
      _ ≤ (s * N) * (8 * (κ ^ 2 * N ^ 2 * M ^ 2)) := by gcongr
      _ = _ := by ring
  have e2 : n * (3 * n * K₁) ≤ 3 * κ * (N ^ 3 * M) := by
    calc
      _ ≤ N * (3 * N * (κ * N * M)) := by gcongr
      _ = _ := by ring
  have e3 : n * u ≤ cu * (N ^ 4 * M ^ 4) := by
    calc
      _ ≤ N * (cu * N ^ 3 * M ^ 4) := by gcongr
      _ = _ := by ring
  have e4 : n * (w * K₁ + (a₁ + a₂) * (8 * K₁ ^ 2)) ≤
      aw * κ * (N ^ 6 * M ^ 2) + 8 * am * κ ^ 2 * (N ^ 7 * M ^ 4) := by
    calc
      _ ≤ N * (aw * N ^ 4 * M * (κ * N * M) +
          am * N ^ 4 * M ^ 2 * (8 * (κ ^ 2 * N ^ 2 * M ^ 2))) := by gcongr
      _ = _ := by ring
  have hp (a b : ℕ) (ha : a ≤ 7) (hb : b ≤ 4) : N ^ a * M ^ b ≤ N ^ 7 * M ^ 4 :=
    Nat.mul_le_mul (Nat.pow_le_pow_right hN1 ha) (Nat.pow_le_pow_right hM1 hb)
  calc
    _ ≤ 8 * s * κ ^ 2 * (N ^ 3 * M ^ 2) + 3 * κ * (N ^ 3 * M) + cu * (N ^ 4 * M ^ 4) +
        (aw * κ * (N ^ 6 * M ^ 2) + 8 * am * κ ^ 2 * (N ^ 7 * M ^ 4)) :=
      Nat.add_le_add (Nat.add_le_add (Nat.add_le_add e1 e2) e3) e4
    _ ≤ 8 * s * κ ^ 2 * (N ^ 7 * M ^ 4) + 3 * κ * (N ^ 7 * M ^ 4) + cu * (N ^ 7 * M ^ 4) +
        (aw * κ * (N ^ 7 * M ^ 4) + 8 * am * κ ^ 2 * (N ^ 7 * M ^ 4)) := by
      have h1 := hp 3 2 (by norm_num) (by norm_num)
      have h2 := hp 3 1 (by norm_num) (by norm_num)
      have h3 := hp 4 4 (by norm_num) (by norm_num)
      have h4 := hp 6 2 (by norm_num) (by norm_num)
      rw [pow_one] at h2
      gcongr
    _ = _ := by ring

variable {α : Type*} [MetricSpace α] [DecidableEq α]

namespace StreamState

variable {g s q : ℕ} {xs : List α} {a : StreamState α}

theorem Valid.layout_length (h : Valid g s q xs a) (hg : 0 < g) :
    a.sealed.length + a.active.length = xs.length := by
  have he := (h.word_perm hg).length_eq
  simpa [layout, Layout.word, Layout.shift] using he

theorem Valid.batches_length (h : Valid g s q xs a) : a.batches.length ≤ xs.length := by
  have he := h.size
  have h' := batches_length_le a.batches (fun b hm => (h.schedule.2.1 b hm).2.2.1)
  omega

end StreamState

theorem arrayState_layoutWithOps_le {q n : ℕ} (hq : 0 < q) (hn : 0 < n) {p : List α}
    (hp : p.length ≤ n) :
    (arrayState q n p).layoutWithOps (reservationOps (7 * q) (binaryGrowth n q)) ≤
      layoutBound q n := by
  have hv := arrayState_valid hq hn hp
  have hg : 0 < 7 * q := by omega
  have hl := hv.layout_length hg
  have hb := hv.batches_length
  exact layoutWithOps_le _ _ (by omega) (fun b hm => reservationOps_le _ _ b
    (hv.schedule.2.1 b hm).2.1 (batchDepth_limit hn hq (hv.schedule.2.1 b hm).2.1)) (by omega)

variable (d : α → α → BinaryDistance)
variable (hval : ∀ a b, ((d a b).value : ℝ) = dist a b) (hden : ∀ a b, 0 < (d a b).den)

include hval hden

/-- For an exact oracle, the band computed by `binaryStreamStep` from the guide of `xs` is
`guideBand xs`. -/
theorem binaryBand_cycle {xs : List α} {t : State α} (hc : onlineCore xs = some t) :
    binaryBand (distanceCycle d t.tour) = some (guideBand xs) := by
  have hmem (x : α) (hx : x ∈ t.tour) : x ∈ xs := by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    exact onlineCore_entry_mem hc hp
  rw [binaryBand_eq _ (distanceCycle_den d hden _), distanceCycle_value d hval hden]
  unfold guideBand guideLength
  rw [onlineTour, hc]
  change some (scaleBand (listCycleLength t.tour)) =
    some (scaleBand (listCycleLength (expand xs t.tour)))
  rw [listCycleLength_expand xs t.tour hmem]

omit [DecidableEq α] in
/-- The level from which a request climbs to the base of a batch is the birth of its node, at
most `2B + 1` in absolute value. -/
theorem binarySite_birth_abs {xs : List α} {t : State α} (hc : onlineCore xs = some t) (B : ℕ)
    (hB : pairWidth d xs ≤ B) (y : α) :
    ((binarySite d t y).birth.untopD 0).natAbs ≤ 2 * B + 1 := by
  unfold binarySite
  cases hf : t.entries.find? (fun p => (d p.point y).num = 0) with
  | none => simp [Entry.root]
  | some e =>
    have he := List.mem_of_find?_eq_some hf
    rw [Option.getD_some]
    by_cases htop : e.birth = ⊤
    · rw [htop]
      simp
    · obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp htop
      rw [← hk, WithTop.untopD_coe]
      have := onlineCore_birth_abs d hval hden hc he hk.symm
      omega

theorem readOps_le_readBound {q n B : ℕ} (hq : 0 < q) (hn : 0 < n) {xs : List α}
    {t : State α} (hc : onlineCore xs = some t) (hxs : xs.length ≤ n)
    (hB : ∀ a ∈ xs, ∀ b ∈ xs, (d a b).width ≤ B) (b : Batch) (hbq : b.number ≤ q)
    (hj : guideBand xs = some b.level) :
    readOps d t (7 * q) (binaryGrowth n q) xs b ≤ readBound q n B := by
  let g := 7 * q
  let s := binaryGrowth n q
  let H := depthLimit q n
  let W := bandWidth n B
  let L := ascentLimit g B H (2 * W + 1)
  have hent : t.entries.length ≤ n := (onlineCore_entry_length_le hc).trans hxs
  obtain ⟨ds, hruns⟩ := onlineCore_runs hc
  have hkey : ∀ a, (recordAt t a).key.length ≤ n := fun a =>
    (hruns.recordAt_key_length a).trans hent
  have hJ : b.level.natAbs ≤ 2 * W + 1 := (guideBand_abs d hval hden hc B hB n hxs).2 _ hj
  have hH : binaryDepth g (b.capacity s) ≤ H := batchDepth_limit hn hq hbq
  have hpw : pairWidth d xs ≤ B := pairWidth_le hB
  have hsuf : (suffix xs b.used).length ≤ n := by
    simp only [suffix, List.length_drop]
    omega
  refine readOps_le d t g s xs b hbq hxs (occupiedOps_le d t g (b.capacity s) b.level
    (suffix xs b.used) hent hkey hsuf hH (fun y _ => ?_) (fun i hi => ?_))
  · refine (bottomClimb_limit g (binaryDepth g (b.capacity s)) b.level _ B
      (binarySite_birth_abs d hval hden hc B hpw y)).trans ?_
    unfold ascentLimit
    gcongr
  · obtain ⟨h₁, h₂⟩ := groupedExponent_limit g (binaryDepth g (b.capacity s)) i b.level hi
    have he : b.level.natAbs + g * (binaryDepth g (b.capacity s) + 1) ≤ L := by
      have := Nat.mul_le_mul_left g (Nat.add_le_add_right hH 1)
      unfold L ascentLimit
      omega
    exact ⟨h₁.trans he, h₂.trans he⟩

theorem streamStepOps_le {q n B : ℕ} (hq : 0 < q) (hn : 0 < n) {p : List α} {x : α}
    (hlen : p.length < n) (hB : ∀ a ∈ p ++ [x], ∀ b ∈ p ++ [x], (d a b).width ≤ B) :
    streamStepOps d (7 * q) (binaryGrowth n q) (p, onlineCore p, arrayState q n p) x ≤
      streamStepBound q n B := by
  have hxs : (p ++ [x]).length ≤ n := by
    rw [List.length_append, List.length_singleton]
    omega
  have hcore : onlineStep (onlineCore p) x = onlineCore (p ++ [x]) := by
    simp only [onlineCore, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hs : binaryGrowth n q = epochGrowth n q := binaryGrowth_eq hn hq
  have hv := arrayState_valid hq hn hlen.le
  have hv' := arrayState_valid hq hn hxs
  unfold streamStepOps
  dsimp only
  rw [adaptiveBinaryStep_eq d _ x hval hden, hcore]
  cases ht : onlineCore (p ++ [x]) with
  | none => exact Ops.zero_le _
  | some t =>
    dsimp only
    rw [binaryBand_cycle d hval hden ht]
    dsimp only
    have hent : t.entries.length ≤ n := (onlineCore_entry_length_le ht).trans hxs
    have hw := (guideBand_abs d hval hden ht B hB n hxs).1
    have hcyc : cycleOps t.tour ≤ words (3 * n + 1) + mults (3 * n) := by
      refine (cycleOps_le _).trans ?_
      have : t.tour.length ≤ n := by simpa [State.tour] using hent
      gcongr
    have hread : ∀ j' b, guideBand (p ++ [x]) = some j' →
        (scheduleStep (binaryGrowth n q) j' (arrayState q n p).batches).head? = some b →
        readOps d t (7 * q) (binaryGrowth n q) (p ++ [x]) b ≤ readBound q n B := by
      intro j' b hj hb
      have hsched : (arrayState q n (p ++ [x])).batches =
          scheduleStep (binaryGrowth n q) j' (arrayState q n p).batches := by
        rw [arrayState_snoc, hj, StreamState.step_schedule, hs]
      have hm : b ∈ (arrayState q n (p ++ [x])).batches := by
        rw [hsched]
        exact List.mem_of_mem_head? hb
      have hlev : guideBand (p ++ [x]) = some b.level := by
        rw [hv'.level, hsched, hb]
        rfl
      exact readOps_le_readBound d hval hden hq hn ht hxs hB b (hv'.schedule.2.1 b hm).2.1 hlev
    have hsealed : (arrayState q n p).sealed.length ≤ n := by
      have := hv.layout_length (by omega)
      omega
    have hstep := stepWithOps_le (reservationOps (7 * q) (binaryGrowth n q))
      (readOps d t (7 * q) (binaryGrowth n q) (p ++ [x])) (binaryGrowth n q) (arrayState q n p)
      (guideBand (p ++ [x])) hsealed (fun b hm => (hv.schedule.2.1 b hm).2.1)
      (fun j' b hj hb => hread j' b hj hb) (arrayState_layoutWithOps_le hq hn hlen.le)
    unfold streamStepBound
    exact Ops.add_le_add (Ops.add_le_add (Ops.add_le_add (words_le_words hent) hcyc)
      (bandOps_le _ hw)) (Ops.add_le_add (words_le_words (by omega)) hstep)

omit hval hden in
/-- The cells charged for arrival `i` of `xs` when `n` is not below the cutoff: the step of the
guide that receives `xs[i]` (`stepCells` at word size `B`, as in `prefixWork`), and, priced at the
word size `wordLimit q n B`, the rest of `binaryStreamStep` (`streamStepOps`) on the state
`(xs.take i, onlineCore (xs.take i), arrayState q n (xs.take i))`, which is the state of
`binaryStream` before the arrival for an exact oracle (`binaryStream_eq`), and the contents of the
array after the arrival (`layoutWith`, `StreamState.layoutWithOps`). -/
noncomputable def arrayArrivalCells (q n B : ℕ) (xs : List α) (i : Fin xs.length) : ℕ :=
  let p := xs.take i.val
  let g := 7 * q
  let s := binaryGrowth n q
  stepCells d i.val B (onlineCore p) xs[i] +
    (streamStepOps d g s (p, onlineCore p, arrayState q n p) xs[i] +
      (arrayState q n (xs.take (i.val + 1))).layoutWithOps (reservationOps g s)).cells
      (wordLimit q n B)

omit hval hden in
/-- The work of `binaryArray d q n` on the arrivals `xs`, with the contents of the array written
out after every arrival, priced at the word size `wordLimit q n B`: the work done once
(`setupOps`); then, if `n` is below the cutoff, the contents `arrivalLayout` of each prefix
(for each request, a cell and an increment of `zipIdx` and a cell of `map`), and otherwise the
charges `arrayArrivalCells` of the arrivals. -/
noncomputable def arrayPrefixWork (q n B : ℕ) (xs : List α) : ℕ :=
  (setupOps q n).cells (wordLimit q n B) +
    if n < binaryCutoff q then
      ∑ i : Fin xs.length, (words (3 * (i.val + 1))).cells (wordLimit q n B)
    else ∑ i : Fin xs.length, arrayArrivalCells d q n B xs i

/-- For an exact oracle and at most `n` arrivals whose distances have width at most `B`, the work
of the array allocator is at most `arrayPolynomial q n B`. -/
theorem arrayPrefixWork_polynomial {q n B : ℕ} (hq : 0 < q) (hn : 0 < n) {xs : List α}
    (hlen : xs.length ≤ n) (hB : ∀ a ∈ xs, ∀ b ∈ xs, (d a b).width ≤ B) :
    arrayPrefixWork d q n B xs ≤ arrayPolynomial q n B := by
  unfold arrayPrefixWork arrayPolynomial
  dsimp only
  set K := wordLimit q n B with hK
  have hsetup : (setupOps q n).cells K ≤ (setupBound q n).price K :=
    (Ops.cells_le_price K _).trans (Ops.price_mono K (setupOps_le q n))
  split
  · have hlow : ∑ i : Fin xs.length, (words (3 * (i.val + 1))).cells K ≤ n * (3 * n * (K + 1)) := by
      calc
        _ ≤ ∑ _ : Fin xs.length, 3 * n * (K + 1) := by
          refine sum_le_sum fun i _ => ?_
          simp only [Ops.cells, Ops.words_word, Ops.words_mul, Ops.words_div, Nat.zero_mul,
            Nat.add_zero]
          have := i.isLt
          exact Nat.mul_le_mul_right _ (by omega)
        _ = xs.length * (3 * n * (K + 1)) := by simp
        _ ≤ _ := Nat.mul_le_mul_right _ hlen
    omega
  · have harr (i : Fin xs.length) : arrayArrivalCells d q n B xs i ≤
        stepCells d i.val B (onlineCore (xs.take i.val)) xs[i] + (arrivalBound q n B).price K := by
      have hsplit : xs.take i.val ++ [xs[i]] = xs.take (i.val + 1) :=
        List.take_append_getElem i.isLt
      have hB' : ∀ a ∈ xs.take i.val ++ [xs[i]], ∀ b ∈ xs.take i.val ++ [xs[i]],
          (d a b).width ≤ B := by
        rw [hsplit]
        exact fun a ha b hb => hB a (List.take_subset _ _ ha) b (List.take_subset _ _ hb)
      have hi : (xs.take i.val).length < n := by
        rw [List.length_take]
        have := i.isLt
        omega
      have hstep := streamStepOps_le d hval hden hq hn hi hB'
      have hlay := arrayState_layoutWithOps_le hq hn (p := xs.take (i.val + 1)) (by
        rw [List.length_take]
        omega)
      unfold arrayArrivalCells
      dsimp only
      refine Nat.add_le_add_left ((Ops.cells_le_price K _).trans (Ops.price_mono K ?_)) _
      exact Ops.add_le_add hstep hlay
    have hguide : prefixWork d xs B ≤ n * updatePolynomial n B :=
      (actual_prefix_work_polynomial d xs B hB).trans (by unfold updatePolynomial; gcongr)
    have hsum : ∑ i : Fin xs.length, arrayArrivalCells d q n B xs i ≤
        n * updatePolynomial n B + n * (arrivalBound q n B).price K := by
      calc
        _ ≤ ∑ i : Fin xs.length, (stepCells d i.val B (onlineCore (xs.take i.val)) xs[i] +
            (arrivalBound q n B).price K) := sum_le_sum fun i _ => harr i
        _ = prefixWork d xs B + xs.length * (arrivalBound q n B).price K := by
          rw [sum_add_distrib]
          simp [prefixWork]
        _ ≤ _ := Nat.add_le_add hguide (Nat.mul_le_mul_right _ hlen)
    omega

end DeterministicInsertion.Extension
