module

public import DeterministicInsertion.Extensions.ArrayWork

/-!
# Word sizes of the array allocator

The operations of the allocator are counted along its code in `ArrayOps` and priced in `ArrayCost`
at one word size `wordLimit q n B` for at most `n` arrivals whose distances have width at most `B`
(as in the guide, labels and distance lookups are opaque, and integer operations use schoolbook
arithmetic). With `g = 7q`, `H = depthLimit q n` a bound for the depth of a batch,
`W = bandWidth n B` a bound for the width of the length of the guide, and
`L = ascentLimit g B H (2W + 1)` a bound for the climbs and the exponents of the slots, this file
shows that the operands fit:
* the band: the length of the guide has width at most `W` and its band `J` satisfies
  `|J| ≤ 2W + 1` (`guideBand_abs`); the scales and cross products of its search are below
  `2 ^ (5W)` (`band_operand_bounds`);
* a placement: every climb from a request to the base of its batch has at most `L` steps, every
  slot fraction is below `2 ^ (B + 8L + 4)`, and the tests of the depth `N * 2 ^ (gk)` and
  `3 ^ (gk)` are below `2 ^ wordLimit q n B` (`batch_operand_bounds`, `depth_operand_bounds`), the
  depth is at most `H` (`batchDepth_limit`), and the addresses of a batch of depth `h` are below
  `(n + 1) * binaryRadix g ^ h` (`Routing.cells_address_le`);
* the reservations and the cells of the array are below `2 ^ wordLimit q n B`
  (`reservation_word_bound`);
* the constants, the cutoff and the growth factor (`setup_operand_bounds`).

Ages, serial numbers, counters and lengths are at most `n`, and levels at most `2B + 1` in absolute
value (`Snapshot.birth_abs`); `wordLimit_covers` collects the inequalities between these sizes and
the word size.
-/

@[expose] public section

open Finset
open scoped BigOperators Classical

namespace DeterministicInsertion.Extension

/-- A bound for the depth of a batch of capacity at most `n ^ q` (`batchDepth_limit`). -/
def depthLimit (q n : ℕ) : ℕ := 2 * (q*n+1) + 1
/-- A bound for the width of the length of a tour through `n` requests whose distances have width
at most `B` (`guideBand_abs`). -/
def bandWidth (n B : ℕ) : ℕ := (B+1)*n + 1
/-- A bound for the climbs and the exponents of a batch of depth `h` at a level `J` with grouping
`g` (`bottomClimb_limit`, `groupedExponent_limit`). -/
def ascentLimit (g B h J : ℕ) : ℕ := J + g*(h+1) + 2*B + 2

theorem batchCapacity_size {q n : ℕ} (hn : 0 < n) (hq : 0 < q)
    {b : Batch} (hb : b.number ≤ q) :
    (b.capacity (binaryGrowth n q)).size ≤ q*n+1 := by
  have hs : binaryGrowth n q ≤ n := (binaryGrowth_le hq).trans (max_le (by omega) le_rfl)
  have hp : b.capacity (binaryGrowth n q) ≤ n^q :=
    (Nat.pow_le_pow_left hs _).trans (pow_le_pow_right₀ (show 1 ≤ n from hn) hb)
  apply Nat.size_le.mpr
  calc
    _ ≤ n^q := hp
    _ ≤ (2^n)^q := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
    _ < 2^(q*n+1) := by
      rw [← pow_mul, Nat.mul_comm n q]
      exact Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)

theorem batchDepth_limit {q n : ℕ} (hn : 0 < n) (hq : 0 < q)
    {b : Batch} (hb : b.number ≤ q) :
    binaryDepth (7*q) (b.capacity (binaryGrowth n q)) ≤ depthLimit q n :=
  (binaryDepth_le (show 0 < 7*q by omega)).trans (by have := batchCapacity_size hn hq hb; unfold depthLimit; omega)

theorem bottomClimb_limit (g h : ℕ) (j k : ℤ) (B : ℕ) (hk : k.natAbs ≤ 2*B+1) :
    let base := j - (g : ℤ)*h
    (base - min k base).toNat ≤ ascentLimit g B h j.natAbs := by
  dsimp only
  have hm : (j - (g : ℤ)*h).natAbs ≤ j.natAbs + g*h := by
    simpa [sub_eq_add_neg, Int.natAbs_mul] using
      (Int.natAbs_add_le j (-((g : ℤ)*h)))
  unfold ascentLimit
  rw [Nat.mul_add, Nat.mul_one]
  omega

theorem groupedExponent_limit (g h i : ℕ) (j : ℤ) (hi : i < h) :
    let k := bandLevel (j - (g : ℤ)*h) g (i+1)
    k.natAbs ≤ j.natAbs+g*(h+1) ∧ (k-g).natAbs ≤ j.natAbs+g*(h+1) := by
  have he (r : ℕ) (hr : r ≤ h) :
      (bandLevel (j - (g : ℤ)*h) g r).natAbs ≤ j.natAbs+g*(h+1) := by
    have he : bandLevel (j - (g : ℤ)*h) g r = j - (g : ℤ) * (↑(h-r) : ℤ) := by
      rw [bandLevel, Nat.cast_sub hr]; ring
    rw [he, sub_eq_add_neg]
    exact (Int.natAbs_add_le ..).trans (by simp [Int.natAbs_mul]; gcongr; omega)
  dsimp only
  rw [bandLevel_sub _ _ (by omega : 0 < i+1), Nat.add_sub_cancel]
  exact ⟨he _ (by omega), he _ hi.le⟩

section Input

variable {α : Type*} [MetricSpace α] [DecidableEq α] {xs : List α}
variable (d : α → α → BinaryDistance)
variable (hval : ∀ a b, ((d a b).value : ℝ) = dist a b)
variable (hden : ∀ a b, 0 < (d a b).den)

include hval hden

omit [DecidableEq α] in
theorem Snapshot.birth_abs (P : Snapshot xs) (B : ℕ)
    (hB : ∀ a ∈ xs, ∀ b ∈ xs, (d a b).width ≤ B) (p : P.state.Node) :
    (P.tree.birth p).natAbs ≤ 2*B+1 := by
  by_cases he : p = P.tree.root
  · subst p
    simp [Snapshot.tree, Runs.identityTree, Runs.levelTree, State.birthLevel, State.rootNode, Entry.root]
  · let e := P.tree.birth p
    let a := P.tree.parent p
    let D := d (P.tree.point a) (P.tree.point p)
    have h₀ : scale e < (D.value : ℝ) := by rw [hval]; exact (P.tree.edge p he).2.2.1
    have h₁ : (D.value : ℝ) ≤ scale (e+1) := by rw [hval]; exact (P.tree.edge p he).2.2.2.1
    have hp := (scale_pos e).trans h₀
    have hm (r : P.state.Node) : P.tree.point r ∈ xs :=
      P.points.mp (List.mem_map_of_mem (State.mem_records.mp r.2))
    have hD := BinaryDistance.fits_of_width (hB _ (hm a) _ (hm p)) (hden ..)
    have hN : 0 < D.num := Nat.pos_of_ne_zero (fun hz => hp.ne' ((binaryDistance_zero_iff D hD.1).mp hz))
    have ⟨ha,hb⟩ := binary_ratio_bounds hN hD.1 hD.2.1 hD.2.2
    have hbounds := roundUp_bounds hp
      (by simpa [BinaryDistance.value] using ha) (by simpa [BinaryDistance.value] using hb)
    have hk : roundUp (D.value : ℝ) hp = e+1 := by
      have h := (roundUp_le_iff _ hp (e+1)).mpr h₁
      have h' := not_le.mpr h₀
      rw [← roundUp_le_iff _ hp e] at h'
      omega
    rw [hk] at hbounds
    change e.natAbs ≤ _
    omega

omit [DecidableEq α] hval hden in
theorem Snapshot.token_birth (P : Snapshot xs) (p : P.state.Node) {tok : OrderToken}
    (ht : tok ∈ p.val.address) :
    ∃ a : P.state.Node, tok = branchToken (P.tree.right a) (P.tree.birth a) (P.tree.age a) := by
  by_cases hp : p = P.tree.root
  · subst p
    exact (List.not_mem_nil ht).elim
  · have he := (P.tree.edge p hp).2.2.2.2
    change p.val.address = (P.tree.parent p).val.address ++
      branchKey (P.tree.right p) (P.tree.birth p) (P.tree.age p) at he
    rw [he, List.mem_append] at ht
    rcases ht with ht | ht
    · exact P.token_birth (P.tree.parent p) ht
    · exact ⟨p,List.mem_singleton.mp ht⟩
termination_by p.val.age
decreasing_by exact (P.tree.edge p hp).1

omit [DecidableEq α] in
theorem Snapshot.token_magnitudes (P : Snapshot xs) (B : ℕ)
    (hB : ∀ a ∈ xs, ∀ b ∈ xs, (d a b).width ≤ B) (p : P.state.Node)
    {tok : OrderToken} (ht : tok ∈ p.val.key) :
    (ofLex tok).1.natAbs ≤ 1 ∧ (ofLex (ofLex tok).2).1.natAbs ≤ 2*B+1 ∧
      tokenAge tok < P.state.entries.length := by
  rw [Entry.key,List.mem_append] at ht
  rcases ht with ht | ht
  · obtain ⟨a,rfl⟩ := P.token_birth p ht
    have h := P.birth_abs d hval hden B hB a
    have ha := P.runs.distinct.hierarchy.2.1 a.val (State.mem_records.mp a.2)
    have he : P.tree.age a < P.state.entries.length := ha
    cases P.tree.right a <;> simp [branchToken, orderToken, h, he, tokenAge]
  · obtain rfl := List.mem_singleton.mp ht
    have hp := P.runs.distinct.hierarchy.2.1 p.val (State.mem_records.mp p.2)
    change 0 ≤ 1 ∧ 0 ≤ 2*B+1 ∧ 0 < _
    omega

theorem guideBand_abs {t : State α} (hc : onlineCore xs = some t) (B : ℕ)
    (hB : ∀ a ∈ xs, ∀ b ∈ xs, (d a b).width ≤ B)
    (n : ℕ) (hn : xs.length ≤ n) :
    (distanceCycle d t.tour).width ≤ bandWidth n B ∧
      ∀ j, guideBand xs = some j → j.natAbs ≤ 2 * bandWidth n B + 1 := by
  have hmem (x : α) (hx : x ∈ t.tour) : x ∈ xs := by
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
    exact onlineCore_entry_mem hc hp
  have hfit := distanceCycle_fits d B t.tour (fun a ha b hb =>
    BinaryDistance.fits_of_width (hB a (hmem a ha) b (hmem b hb)) (hden a b))
  have hlen : t.tour.length ≤ n := by
    simp only [State.tour, List.length_map]
    exact (onlineCore_entry_length_le hc).trans hn
  have hw : (distanceCycle d t.tour).width ≤ bandWidth n B :=
    (BinaryDistance.width_le_of_fits hfit).trans (by unfold bandWidth; gcongr)
  refine ⟨hw,fun j hj => ?_⟩
  have he : binaryBand (distanceCycle d t.tour) = some (some j) := by
    rw [binaryBand_eq _ (distanceCycle_den d hden _), distanceCycle_value d hval hden]
    unfold guideBand guideLength at hj
    rw [onlineTour, hc] at hj
    change scaleBand (listCycleLength (expand xs t.tour)) = some j at hj
    rw [listCycleLength_expand xs t.tour hmem] at hj
    exact congrArg some hj
  exact (binaryBand_abs he).trans (by omega)

end Input

/-- The word size at which the operations of the array allocator are priced, for at most `n`
arrivals whose distances have width at most `B`. -/
def wordLimit (q n B : ℕ) : ℕ :=
  let g := 7*q
  let H := depthLimit q n
  let W := bandWidth n B
  let L := ascentLimit g B H (2*W+1)
  64*(1 + B + W + L + (q+1)*(n+1) + (g+binaryRadix g+binaryRootCopies g+1)*(H+1))

/-- A bound for the cells of a multiplication (`mulCells w w`, `schoolbook_mul_le_wordCells`)
and of a division (`divCells w w`, `divCells_le_wordCells`) of words of at most `w` bits. -/
def wordCells (w : ℕ) : ℕ := 8*(w+1)^2

theorem wordLimit_covers (q n B : ℕ) :
    let g := 7*q
    let H := depthLimit q n
    let W := bandWidth n B
    let L := ascentLimit g B H (2*W+1)
    let K := wordLimit q n B
    5*W+2 ≤ K ∧ B+8*L+5 ≤ K ∧ q*n+2*g*H+2 ≤ K ∧
      n+1+binaryRootCopies g+binaryRadix g*H+2 ≤ K := by
  dsimp only [wordLimit]
  let g := 7*q
  let H := depthLimit q n
  let W := bandWidth n B
  let L := ascentLimit g B H (2*W+1)
  let R := binaryRootCopies g
  let U := binaryRadix g
  let K := 64*(1 + B + W + L + (q+1)*(n+1) + (g+U+R+1)*(H+1))
  change 5*W+2 ≤ K ∧ B+8*L+5 ≤ K ∧ q*n+2*g*H+2 ≤ K ∧ n+1+R+U*H+2 ≤ K
  have hK : K = 64*(1+B+W+L+(q*n+n+q+1)+(g*H+U*H+R*H+H+g+U+R+1)) := by
    dsimp only [K]
    ring
  rw [hK]
  rw [Nat.mul_assoc 2 g H]
  omega

theorem schoolbook_mul_le_wordCells {a b w : ℕ} (ha : a ≤ w) (hb : b ≤ w) :
    mulCells a b ≤ wordCells w := by
  refine (mulCells_bound _ _).trans ((Nat.mul_le_mul hb (Nat.add_le_add ha hb)).trans ?_)
  unfold wordCells
  nlinarith

section Setup

/-- The operands of the work that does not depend on the arrivals fit the word size
`wordLimit q n B` when `0 < q` and `0 < n`. With `g = 7q`: the values of `binaryPreferred g` and
`binaryOverflow g` are at most `12 * 3 ^ g + 2 ^ g`, and those of `binaryRootCopies g` at most
`3 * (15 * 9 ^ g + 6 ^ g) + 4 ^ g * binaryOverflow g`; the values of `binaryCutoff q` (the
constants, their products, and the powers of `1 + 8 * K_root * B`) are at most the cutoff; and
the guesses of Newton's method in `binaryGrowth n q` decrease from `n - 1`, so that its values
are at most `(n - 1) ^ q` or `(q + 1) * n`. -/
theorem setup_operand_bounds {q n : ℕ} (hq : 0 < q) (hn : 0 < n) (B : ℕ) :
    12 * 3 ^ (7 * q) + 2 ^ (7 * q) < 2 ^ wordLimit q n B ∧
      3 * (15 * 9 ^ (7 * q) + 6 ^ (7 * q)) + 4 ^ (7 * q) * binaryOverflow (7 * q) <
        2 ^ wordLimit q n B ∧
      binaryCutoff q < 2 ^ wordLimit q n B ∧ (n - 1) ^ q < 2 ^ wordLimit q n B ∧
      (q + 1) * n < 2 ^ wordLimit q n B := by
  have hK : wordLimit q n B = 64 * (1 + B + bandWidth n B +
      ascentLimit (7 * q) B (depthLimit q n) (2 * bandWidth n B + 1) + (q + 1) * (n + 1) +
      (7 * q + binaryRadix (7 * q) + binaryRootCopies (7 * q) + 1) * (depthLimit q n + 1)) := rfl
  have hcut : binaryCutoff q = (1 + 8 * binaryRootCopies (7 * q) * binaryRadix (7 * q)) ^ q := rfl
  have hO : binaryOverflow (7 * q) ≤ 2 * 3 ^ (7 * q) + 2 ^ (7 * q) := by
    unfold binaryOverflow
    exact (Nat.div_le_self _ _).trans (Nat.sub_le _ _)
  have hH : 2 * q + 3 ≤ depthLimit q n := by
    have := Nat.mul_le_mul_left q hn
    unfold depthLimit
    omega
  generalize wordLimit q n B = K at hK ⊢
  generalize binaryOverflow (7 * q) = O at hO ⊢
  generalize binaryCutoff q = C at hcut ⊢
  generalize binaryRootCopies (7 * q) = R at hK hcut
  generalize binaryRadix (7 * q) = U at hK hcut
  generalize depthLimit q n = H at hK hH
  generalize bandWidth n B = W at hK
  generalize ascentLimit (7 * q) B H (2 * W + 1) = L at hK
  generalize hg : 7 * q = g at hK hO ⊢
  generalize hX : (g + U + R + 1) * (H + 1) = X at hK
  generalize hY : (q + 1) * (n + 1) = Y at hK
  have hX₁ : g + U + R + 1 ≤ X := hX ▸ Nat.le_mul_of_pos_right _ (by omega)
  have hX₂ : (R + U + 4) * q ≤ X := by
    rw [← hX]
    calc
      (R + U + 4) * q ≤ (g + U + R + 1) * q := Nat.mul_le_mul_right q (by omega)
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  have hY₁ : n * q ≤ Y := by rw [← hY]; nlinarith
  have hY₂ : (q + 1) * n ≤ Y := by rw [← hY]; exact Nat.mul_le_mul_left _ (by omega)
  have hpow (a k e : ℕ) (ha : a ≤ 2 ^ k) : a ^ e ≤ 2 ^ (k * e) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left ha e
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h3 : 3 ^ g ≤ 2 ^ (2 * g) := hpow 3 2 g (by norm_num)
    have h2 : 2 ^ g ≤ 2 ^ (2 * g) := Nat.pow_le_pow_right (by decide) (by omega)
    calc
      12 * 3 ^ g + 2 ^ g < 16 * 2 ^ (2 * g) := by
        have : 0 < 2 ^ (2 * g) := by positivity
        omega
      _ = 2 ^ (2 * g + 4) := by rw [pow_add]; ring
      _ ≤ 2 ^ K := Nat.pow_le_pow_right (by decide) (by omega)
  · have h9 : 9 ^ g ≤ 2 ^ (4 * g) := hpow 9 4 g (by norm_num)
    have h6 : 6 ^ g ≤ 2 ^ (4 * g) := hpow 6 4 g (by norm_num)
    have h12 : 12 ^ g ≤ 2 ^ (4 * g) := hpow 12 4 g (by norm_num)
    have h23 : 2 ^ g ≤ 3 ^ g := Nat.pow_le_pow_left (by decide) g
    have h4 : 4 ^ g * O ≤ 3 * 2 ^ (4 * g) := by
      calc
        4 ^ g * O ≤ 4 ^ g * (3 * 3 ^ g) := Nat.mul_le_mul_left _ (by omega)
        _ = 3 * 12 ^ g := by rw [show (12 : ℕ) = 4 * 3 by rfl, mul_pow]; ring
        _ ≤ 3 * 2 ^ (4 * g) := Nat.mul_le_mul_left 3 h12
    calc
      3 * (15 * 9 ^ g + 6 ^ g) + 4 ^ g * O < 64 * 2 ^ (4 * g) := by
        have : 0 < 2 ^ (4 * g) := by positivity
        omega
      _ = 2 ^ (4 * g + 6) := by rw [pow_add]; ring
      _ ≤ 2 ^ K := Nat.pow_le_pow_right (by decide) (by omega)
  · have hM : 1 + 8 * R * U ≤ 2 ^ (R + U + 4) := by
      have hR := Nat.lt_two_pow_self (n := R)
      have hU := Nat.lt_two_pow_self (n := U)
      have hRU : R * U ≤ 2 ^ R * 2 ^ U := Nat.mul_le_mul hR.le hU.le
      have h1 : 1 ≤ 2 ^ R * 2 ^ U := Nat.one_le_iff_ne_zero.mpr (by positivity)
      have he : 2 ^ (R + U + 4) = 16 * (2 ^ R * 2 ^ U) := by rw [pow_add, pow_add]; ring
      rw [he]
      nlinarith
    rw [hcut]
    calc
      (1 + 8 * R * U) ^ q ≤ 2 ^ ((R + U + 4) * q) := hpow _ _ q hM
      _ < 2 ^ K := Nat.pow_lt_pow_right (by decide) (by omega)
  · calc
      (n - 1) ^ q ≤ n ^ q := Nat.pow_le_pow_left (Nat.sub_le n 1) q
      _ ≤ 2 ^ (n * q) := hpow n n q Nat.lt_two_pow_self.le
      _ < 2 ^ K := Nat.pow_lt_pow_right (by decide) (by omega)
  · calc
      (q + 1) * n < 2 ^ ((q + 1) * n) := Nat.lt_two_pow_self
      _ ≤ 2 ^ K := Nat.pow_le_pow_right (by decide) (by omega)

/-- The operands of the search of `binaryDepth` for a batch of number at most `q`: every test
`depthFits (7q) N k` forms `N * 2 ^ (7q k)` and `3 ^ (7q k)`, which are below `2 ^ K`. -/
theorem depth_operand_bounds {q n : ℕ} (hq : 0 < q) (hn : 0 < n) (B : ℕ) {b : Batch}
    (hb : b.number ≤ q) :
    let g := 7 * q
    let N := b.capacity (binaryGrowth n q)
    ∀ k ≤ binaryDepth g N,
      N * 2 ^ (g * k) < 2 ^ wordLimit q n B ∧ 3 ^ (g * k) < 2 ^ wordLimit q n B := by
  intro g N k hk
  let H := depthLimit q n
  let K := wordLimit q n B
  have hH : binaryDepth g N ≤ H := batchDepth_limit hn hq hb
  have hc : N < 2 ^ (q * n + 1) := Nat.size_le.mp (batchCapacity_size hn hq hb)
  have he : g * k ≤ g * H := Nat.mul_le_mul_left _ (hk.trans hH)
  have hK : q * n + 2 * (g * H) + 2 ≤ K := by
    simpa only [g, H, K, Nat.mul_assoc] using (wordLimit_covers q n B).2.2.1
  refine ⟨?_, ?_⟩
  · have h₀ := Nat.mul_le_mul hc.le (Nat.pow_le_pow_right (by decide : 0 < 2) he)
    rw [← pow_add] at h₀
    exact h₀.trans_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega))
  · have h₀ : (3 : ℕ) ^ (g * k) ≤ (2 ^ 2) ^ (g * k) := Nat.pow_le_pow_left (by decide) _
    rw [← pow_mul] at h₀
    exact h₀.trans_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega))

/-- The operands of the band of a length `D` of width at most `bandWidth n B` (the length of the
guide, `guideBand_abs`): for every candidate `j` of `roundBinary D D.width`, `binaryScale j` and
the two products of `D.le (binaryScale j)` are below `2 ^ wordLimit q n B`. -/
theorem band_operand_bounds {q n B : ℕ} {D : BinaryDistance} (hD : D.width ≤ bandWidth n B)
    {j : ℤ} (hj : j ∈ roundCandidates D.width) :
    (binaryScale j).num < 2 ^ wordLimit q n B ∧ (binaryScale j).den < 2 ^ wordLimit q n B ∧
      D.num * (binaryScale j).den < 2 ^ wordLimit q n B ∧
      (binaryScale j).num * D.den < 2 ^ wordLimit q n B := by
  let W := bandWidth n B
  have hW : 5 * W + 2 ≤ wordLimit q n B := (wordLimit_covers q n B).1
  have hj' : j.natAbs ≤ 2 * W := (candidate_exponent_bound hj).trans (by omega)
  obtain ⟨hu, hv⟩ := binaryScale_size hj'
  obtain ⟨hn, hd⟩ := BinaryDistance.lt_of_width hD
  have h4 : 2 ^ (4 * W) < 2 ^ wordLimit q n B := Nat.pow_lt_pow_right (by decide) (by omega)
  have h5 : 2 ^ (5 * W) ≤ 2 ^ wordLimit q n B := Nat.pow_le_pow_right (by decide) (by omega)
  have he : 2 ^ (5 * W) = 2 ^ W * 2 ^ (4 * W) := by rw [← pow_add]; congr 1; omega
  have he' : 2 ^ (5 * W) = 2 ^ (4 * W) * 2 ^ W := by rw [← pow_add]; congr 1; omega
  refine ⟨hu.trans_lt h4, hv.trans_lt h4, ?_, ?_⟩
  · exact (Nat.mul_lt_mul_of_lt_of_le hn hv (Nat.pow_pos (by decide))).trans_le (he ▸ h5)
  · exact (Nat.mul_lt_mul_of_le_of_lt hu hd (Nat.pow_pos (by decide))).trans_le (he' ▸ h5)

end Setup

section Polynomial

theorem sumMap_le {α : Type*} (l : List α) (f : α → ℕ) (u : ℕ)
    (h : ∀ a ∈ l, f a ≤ u) : (l.map f).sum ≤ l.length * u := by
  induction l with
  | nil => simp
  | cons a r ih =>
    simpa only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul, Nat.add_comm] using
      Nat.add_le_add (h a List.mem_cons_self) (ih (fun b hb => h b (List.mem_cons_of_mem _ hb)))

theorem batches_length_le (l : List Batch) (h : ∀ b ∈ l, 0 < b.used) :
    l.length ≤ (l.map Batch.used).sum := by
  induction l with
  | nil => simp
  | cons b r ih =>
    have hr := ih (fun c hm => h c (List.mem_cons_of_mem _ hm))
    have hb := h b List.mem_cons_self
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    omega

private theorem pow_dyadic (a k : ℕ) : a^k ≤ 2^(a*k) := by
  rw [pow_mul]
  exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _

variable {α : Type*} [MetricSpace α] [DecidableEq α]

theorem reservation_word_bound {q n B : ℕ} (hn : 0 < n) (hq : 0 < q)
    {p : List α} (hp : p.length ≤ n) :
    let a := arrayState q n p
    a.initial + (a.batches.map (binaryReservation (7*q) (binaryGrowth n q))).sum
      < 2 ^ wordLimit q n B := by
  dsimp only
  let a := arrayState q n p
  let g := 7*q
  let H := depthLimit q n
  let u := binaryRadix g
  let r := binaryRootCopies g
  let E := r + u*H
  have hv := arrayState_valid hq hn hp
  have hs := hv.size
  have hi : a.initial ≤ n := by
    change a.initial + (a.batches.map Batch.used).sum = p.length at hs
    omega
  have hl : a.batches.length ≤ n := by
    have h := batches_length_le a.batches (fun b hm => (hv.schedule.2.1 b hm).2.2.1)
    change a.initial + (a.batches.map Batch.used).sum = p.length at hs
    omega
  have h (b : Batch) (hm : b ∈ a.batches) : binaryReservation g (binaryGrowth n q) b ≤ 2^E := by
    have hh := batchDepth_limit hn hq (hv.schedule.2.1 b hm).2.1
    change r*u^binaryDepth g (b.capacity (binaryGrowth n q)) ≤ 2^E
    rw [show 2^E = 2^r * 2^(u*H) by exact pow_add ..]
    exact Nat.mul_le_mul Nat.lt_two_pow_self.le
      ((pow_dyadic ..).trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left u hh)))
  have he : E+(n+1)+1 < wordLimit q n B := by
    have h := (wordLimit_covers q n B).2.2.2
    change n+1+r+u*H+2 ≤ _ at h
    unfold E
    omega
  change a.initial + (a.batches.map (binaryReservation g (binaryGrowth n q))).sum < _
  calc
    _ ≤ n + n*2^E := Nat.add_le_add hi ((sumMap_le a.batches _ _ h).trans (Nat.mul_le_mul_right _ hl))
    _ ≤ 2^(E+(n+1)+1) := by
      have hN : n ≤ 2^(n+1) := Nat.lt_two_pow_self.le.trans
        (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
      have hpos : 1 ≤ (2:ℕ)^E := Nat.one_le_two_pow
      have h₀ := Nat.mul_le_mul_right (2^E) hN
      have h₁ := Nat.mul_le_mul_left (2^(n+1)) hpos
      calc
        _ ≤ 2^(n+1)*2^E + 2^(n+1)*2^E :=
          Nat.add_le_add (hN.trans (by simpa only [Nat.mul_one] using h₁)) h₀
        _ = _ := by
          conv_rhs => rw [pow_succ,pow_add]
          ring
    _ < _ := Nat.pow_lt_pow_right (by decide) he

variable (d : α → α → BinaryDistance)
variable (hval : ∀ a b, ((d a b).value : ℝ) = dist a b) (hden : ∀ a b, 0 < (d a b).den)

include hval hden

theorem batch_operand_bounds {p : List α} (P : Snapshot p) {q n B : ℕ} (hq : 0 < q) (hn : 0 < n)
    (hp : p.length ≤ n) (hB : ∀ a ∈ p, ∀ b ∈ p, (d a b).width ≤ B)
    (b : Batch) (hb : b.number ≤ q) (hj : guideBand p = some b.level) :
    let g := 7*q
    let h := binaryDepth g (b.capacity (binaryGrowth n q))
    let base := b.level - (g : ℤ)*h
    let H := depthLimit q n
    let L := ascentLimit g B H (2*bandWidth n B+1)
    let K := wordLimit q n B
    (∀ x ∈ p, (base - min ((binarySite d P.state x).birth.untopD 0) base).toNat ≤ L) ∧
      (∀ i < h, ∀ a ∈ p, ∀ x ∈ p, ∀ left : Bool,
        let w := slotFraction (d a x) left g (bandLevel base g (i+1))
        w.1.natAbs < 2^K ∧ w.2 < 2^K) ∧
      ∀ k ≤ h, b.capacity (binaryGrowth n q) * 2^(g*k) < 2^K ∧ 3^(g*k) < 2^K := by
  dsimp only
  let g := 7*q
  let N := b.capacity (binaryGrowth n q)
  let h := binaryDepth g N
  let H := depthLimit q n
  let base := b.level - (g : ℤ)*h
  let W := bandWidth n B
  let L := ascentLimit g B H (2*W+1)
  let K := wordLimit q n B
  have hH : h ≤ H := batchDepth_limit hn hq hb
  have hJ : b.level.natAbs ≤ 2*W+1 := (guideBand_abs d hval hden P.core B hB n hp).2 _ hj
  have hL : ascentLimit g B h b.level.natAbs ≤ L := by simp only [L,ascentLimit]; gcongr
  refine ⟨?_,?_,?_⟩
  · intro x hx
    rw [P.binarySite_eq d hval hden ⟨x,hx⟩]
    exact (bottomClimb_limit g h b.level _ B (P.birth_abs d hval hden B hB (P.site ⟨x,hx⟩))).trans hL
  · intro i hi a ha x hx side
    obtain ⟨hl,hu⟩ := groupedExponent_limit g h i b.level hi
    have he : b.level.natAbs+g*(h+1) ≤ 2*L := by
      have hh := Nat.add_le_add hJ (Nat.mul_le_mul_left g (Nat.add_le_add_right hH 1))
      exact hh.trans (by unfold L ascentLimit; omega)
    have hf := BinaryDistance.fits_of_width (hB a ha x hx) (hden a x)
    have ⟨h₀,h₁⟩ := slotFraction_fits _ side g (bandLevel base g (i+1)) B L hf
      (hl.trans he) (hu.trans he)
    have hKL : B+8*L+5 ≤ K := (wordLimit_covers q n B).2.1
    have hm : B+8*L+4 < K := by omega
    have hm' := Nat.pow_lt_pow_right (by decide : 1 < 2) hm
    exact ⟨h₀.trans_lt hm', h₁.trans_lt hm'⟩
  · intro k hk
    have hc : N < 2^(q*n+1) := Nat.size_le.mp (batchCapacity_size hn hq hb)
    have he : g*k ≤ g*H := Nat.mul_le_mul_left _ (hk.trans hH)
    have hK : q*n+2*(g*H)+2 ≤ K := by
      simpa only [g,H,K,Nat.mul_assoc] using (wordLimit_covers q n B).2.2.1
    refine ⟨?_,?_⟩
    · have h₀ := Nat.mul_le_mul hc.le (Nat.pow_le_pow_right (by decide : 0 < 2) he)
      rw [← pow_add] at h₀
      exact h₀.trans_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega))
    · have h₀ : (3:ℕ)^(g*k) ≤ (2^2)^(g*k) := Nat.pow_le_pow_left (by decide) _
      rw [← pow_mul] at h₀
      exact h₀.trans_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega))

end Polynomial

end DeterministicInsertion.Extension
