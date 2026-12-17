module

public import DeterministicInsertion.Rounding

/-!
# Exact binary-distance updates

The implementation compares unreduced numerator-denominator pairs. Its scan examines
at most `4B + 1` scales per old point. The word-size and operation-count bounds below
do not use a real-number oracle or an evaluation of a logarithm.
-/

@[expose] public section

namespace DeterministicInsertion

structure BinaryDistance where
  num : ℕ
  den : ℕ

def BinaryDistance.value (x : BinaryDistance) : ℚ := (x.num : ℚ) / x.den

def BinaryDistance.Fits (x : BinaryDistance) (B : ℕ) : Prop :=
  1 ≤ x.den ∧ x.num ≤ 2 ^ B ∧ x.den ≤ 2 ^ B

def BinaryDistance.le (x y : BinaryDistance) : Bool :=
  decide (x.num * y.den ≤ y.num * x.den)

theorem BinaryDistance.le_iff (x y : BinaryDistance) (hx : 0 < x.den) (hy : 0 < y.den) :
    x.le y ↔ x.value ≤ y.value := by
  have hx' : (0 : ℚ) < x.den := by exact_mod_cast hx
  have hy' : (0 : ℚ) < y.den := by exact_mod_cast hy
  rw [BinaryDistance.le, decide_eq_true_eq, BinaryDistance.value, BinaryDistance.value,
    div_le_div_iff₀ hx' hy']
  exact_mod_cast Iff.rfl

def binaryScale : ℤ → BinaryDistance
  | .ofNat n => ⟨3 ^ n, 2 ^ n⟩
  | .negSucc n => ⟨2 ^ (n + 1), 3 ^ (n + 1)⟩

@[simp] theorem binaryScale_value (j : ℤ) : (binaryScale j).value = (3 / 2 : ℚ) ^ j := by
  cases j with
  | ofNat n => simp [binaryScale, BinaryDistance.value, zpow_natCast, div_pow]
  | negSucc n =>
    simp only [binaryScale, BinaryDistance.value, Nat.cast_pow, Nat.cast_ofNat, zpow_negSucc, ← div_pow]
    rw [← inv_pow, inv_div]

theorem binaryScale_den_pos (j : ℤ) : 0 < (binaryScale j).den := by cases j <;> simp [binaryScale]

def roundBinary (d : BinaryDistance) (B : ℕ) : Option ℤ :=
  (roundCandidates B).find? fun j => d.le (binaryScale j)

theorem roundBinary_eq (d : BinaryDistance) (B : ℕ) (hd : 0 < d.den) :
    roundBinary d B = roundRational d.value B := by
  have he (j : ℤ) : d.le (binaryScale j) = decide (d.value ≤ (3 / 2 : ℚ) ^ j) := by
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq, BinaryDistance.le_iff d _ hd (binaryScale_den_pos j), binaryScale_value]
  simp only [roundBinary, roundRational, he]

def binaryOffer {α : Type*} (d : α → α → BinaryDistance) (x : α) (B : ℕ) (p : Entry α) :
    Option (Offer α) :=
  match roundBinary (d p.point x) B with
  | none => none
  | some j => if p.At j then some ⟨j, p⟩ else none

variable {α : Type*} [MetricSpace α]

theorem binaryOffer_eq (d : α → α → BinaryDistance) (x : α) {B : ℕ} (p : Entry α)
    (hval : ∀ a b, ((d a b).value : ℝ) = dist a b) (hfit : (d p.point x).Fits B)
    (hpos : 0 < dist p.point x) :
    binaryOffer d x B p = offer x p := by
  classical
  have hnum : 1 ≤ (d p.point x).num := by
    by_contra! h
    have hn : (d p.point x).num = 0 := by omega
    have he := hval p.point x
    simp only [BinaryDistance.value, hn, Nat.cast_zero, zero_div, Rat.cast_zero] at he
    linarith
  have strong := binary_ratio_bounds hnum hfit.1 hfit.2.1 hfit.2.2
  have hp : 0 < ((d p.point x).value : ℝ) := by rwa [hval]
  rw [binaryOffer, roundBinary_eq _ _ hfit.1, roundRational_eq hp
    (by simpa only [BinaryDistance.value, Rat.cast_div, Rat.cast_natCast] using strong.1)
    (by simpa only [BinaryDistance.value, Rat.cast_div, Rat.cast_natCast] using strong.2)]
  have hj : roundUp ((d p.point x).value : ℝ) hp = roundUp (dist p.point x) hpos := by
    congr 1
    exact hval _ _
  rw [hj]
  simp only [offer, dite_eq_left hpos]

def scanBinary (d : α → α → BinaryDistance) (x : α) (B : ℕ) :
    List (Entry α) → Offer α → Offer α
  | [], best => best
  | p :: ps, best =>
    match binaryOffer d x B p with
    | none => scanBinary d x B ps best
    | some c => scanBinary d x B ps (if c.preferred best then c else best)

theorem scanBinary_eq (d : α → α → BinaryDistance) (x : α) {B : ℕ} (ps : List (Entry α))
    (hval : ∀ a b, ((d a b).value : ℝ) = dist a b)
    (hfit : ∀ p ∈ ps, (d p.point x).Fits B) (hpos : ∀ p ∈ ps, 0 < dist p.point x)
    (base : Offer α) :
    scanBinary d x B ps base = bestOffer x ps base := by
  induction ps generalizing base with
  | nil => rfl
  | cons p ps ih =>
    have he := binaryOffer_eq d x p hval (hfit p (by simp)) (hpos p (by simp))
    simp only [scanBinary, bestOffer, he]
    cases offer x p <;> exact ih (fun q hq => hfit q (List.mem_cons_of_mem _ hq))
      (fun q hq => hpos q (List.mem_cons_of_mem _ hq)) _

omit [MetricSpace α] in
theorem binaryOffer_spec {d : α → α → BinaryDistance} {x : α} {B : ℕ} {p : Entry α} {c : Offer α}
    (h : binaryOffer d x B p = some c) : c.center = p ∧ c.level ∈ roundCandidates B := by
  unfold binaryOffer at h
  split at h
  · exact absurd h (by simp)
  · rename_i j hj
    split at h
    · cases h
      exact ⟨rfl, List.mem_of_find?_eq_some hj⟩
    · exact absurd h (by simp)

omit [MetricSpace α] in
/-- Without any assumption on `d`, the scan returns its starting offer or an offer of a scanned
entry. -/
theorem scanBinary_spec (d : α → α → BinaryDistance) (x : α) (B : ℕ) (ps : List (Entry α))
    (base : Offer α) :
    scanBinary d x B ps base = base ∨
      ∃ p ∈ ps, binaryOffer d x B p = some (scanBinary d x B ps base) := by
  induction ps generalizing base with
  | nil => exact Or.inl rfl
  | cons p ps ih =>
    rw [scanBinary]
    split
    · rcases ih base with h | ⟨q, hq, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨q, List.mem_cons_of_mem _ hq, h⟩
    · rename_i c hc
      have hnext (b : Offer α) (hb : b = c ∨ b = base) :
          scanBinary d x B ps b = base ∨
            ∃ q ∈ p :: ps, binaryOffer d x B q = some (scanBinary d x B ps b) := by
        rcases ih b with h | ⟨q, hq, h⟩
        · rcases hb with rfl | rfl
          · exact Or.inr ⟨p, List.mem_cons_self, by rw [h]; exact hc⟩
          · exact Or.inl h
        · exact Or.inr ⟨q, List.mem_cons_of_mem _ hq, h⟩
      split
      · exact hnext c (Or.inl rfl)
      · exact hnext base (Or.inr rfl)

def binaryChild (d : α → α → BinaryDistance) (p : Entry α) (x : α) (age : ℕ) (j : ℤ) : Entry α :=
  let r := match p.parent with
    | none => true
    | some (a, _) => if (d a p.point).le (d a x) then p.right else !p.right
  ⟨x, age, j, some (p.point, p.age), r, p.address ++ branchKey r j age⟩

omit [MetricSpace α] in
theorem binaryChild_address (d : α → α → BinaryDistance) (p : Entry α) (x : α) (age : ℕ) (j : ℤ) :
    ∃ r, (binaryChild d p x age j).address = p.address ++ [branchToken r j age] :=
  ⟨_, rfl⟩

omit [MetricSpace α] in
@[simp] theorem binaryChild_key_length (d : α → α → BinaryDistance) (p : Entry α) (x : α) (age : ℕ)
    (j : ℤ) : (binaryChild d p x age j).key.length = p.address.length + 2 := by
  obtain ⟨r, hr⟩ := binaryChild_address d p x age j
  simp [Entry.key, hr]

theorem binaryChild_eq (d : α → α → BinaryDistance) (p : Entry α) (x : α) (age : ℕ) (j : ℤ)
    (hval : ∀ a b, ((d a b).value : ℝ) = dist a b) (hden : ∀ a b, 0 < (d a b).den) :
    binaryChild d p x age j = p.child x age j := by
  classical
  cases he : p.parent with
  | none => simp only [binaryChild, Entry.child, he]
  | some z =>
    obtain ⟨a, k⟩ := z
    have heq : (d a p.point).le (d a x) ↔ dist a p.point ≤ dist a x := by
      rw [BinaryDistance.le_iff _ _ (hden _ _) (hden _ _), ← hval, ← hval]
      exact_mod_cast Iff.rfl
    by_cases h : dist a p.point ≤ dist a x
    · have h' := heq.mpr h
      simp [binaryChild, Entry.child, he, h', h]
    · have h' : (d a p.point).le (d a x) = false := Bool.eq_false_iff.mpr ((not_congr heq).mpr h)
      simp [binaryChild, Entry.child, he, h', h]

def binaryInsert (d : α → α → BinaryDistance) (B : ℕ) (s : State α) (x : α) : Option (State α) :=
  (binaryOffer d x B (Entry.root s.first)).map fun start =>
    let c := scanBinary d x B s.entries start
    let e := binaryChild d c.center x s.entries.length (c.level - 1)
    ⟨s.first, s.entries.orderedInsert Entry.before e,
      (List.mem_orderedInsert Entry.before).mpr (Or.inr s.root_mem)⟩

theorem binaryInsert_eq (d : α → α → BinaryDistance) {B : ℕ} (s : State α) (x : α) (hx : s.Fresh x)
    (hval : ∀ a b, ((d a b).value : ℝ) = dist a b) (hden : ∀ a b, 0 < (d a b).den)
    (hfit : ∀ p ∈ s.entries, (d p.point x).Fits B) :
    binaryInsert d B s x = some (s.insert x hx) := by
  classical
  have hpos : ∀ p ∈ s.entries, 0 < dist p.point x := fun _ h => s.dist_pos_of_fresh hx h
  unfold binaryInsert
  rw [binaryOffer_eq d x _ hval (hfit _ s.root_mem) (hpos _ s.root_mem), s.offer_root x hx]
  simp only [Option.map_some, scanBinary_eq d x s.entries hval hfit hpos, binaryChild_eq d _ _ _ _ hval hden]
  rfl

omit [MetricSpace α] in
/-- Without any assumption on `d`: the center chosen by `binaryInsert` is an entry of the state,
and its level is one of the candidates of the search range. -/
theorem binaryInsert_center {d : α → α → BinaryDistance} {B : ℕ} {s : State α} {x : α}
    {start : Offer α} (h : binaryOffer d x B (Entry.root s.first) = some start) :
    (scanBinary d x B s.entries start).center ∈ s.entries ∧
      (scanBinary d x B s.entries start).level ∈ roundCandidates B := by
  obtain ⟨hc, hl⟩ := binaryOffer_spec h
  rcases scanBinary_spec d x B s.entries start with he | ⟨p, hp, he⟩
  · rw [he, hc]
    exact ⟨s.root_mem, hl⟩
  · obtain ⟨hc', hl'⟩ := binaryOffer_spec he
    exact ⟨hc' ▸ hp, hl'⟩

def roundProbes (test : ℤ → Bool) : List ℤ → ℕ
  | [] => 0
  | j :: l => 1 + if test j then 0 else roundProbes test l

theorem roundProbes_le_length (test : ℤ → Bool) (l : List ℤ) :
    roundProbes test l ≤ l.length := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    simp only [roundProbes, List.length_cons]
    split <;> omega

def binaryProbes (d : α → α → BinaryDistance) (B : ℕ) (s : State α) (x : α) : ℕ :=
  ((Entry.root s.first :: s.entries).map fun p =>
    roundProbes (fun j => (d p.point x).le (binaryScale j)) (roundCandidates B)).sum

omit [MetricSpace α] in
theorem binaryProbes_bound (d : α → α → BinaryDistance) (B : ℕ) (s : State α) (x : α) :
    binaryProbes d B s x ≤ (s.entries.length + 1) * (4 * B + 1) := by
  have h (l : List (Entry α)) :
      (l.map (fun p => roundProbes (fun j => (d p.point x).le (binaryScale j)) (roundCandidates B))).sum ≤
        l.length * (4 * B + 1) := by
    induction l with
    | nil => simp
    | cons p l ih =>
      have h := (roundProbes_le_length (fun j => (d p.point x).le (binaryScale j)) _).trans_eq
        (roundCandidates_length B)
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, one_mul]
      omega
  exact h _

theorem binaryScale_size {j : ℤ} {B : ℕ} (h : j.natAbs ≤ 2 * B) :
    (binaryScale j).num ≤ 2 ^ (4 * B) ∧ (binaryScale j).den ≤ 2 ^ (4 * B) := by
  have hpow (k : ℕ) (hk : k ≤ 2 * B) : 3 ^ k ≤ (2 : ℕ) ^ (4 * B) := by
    calc
      3 ^ k ≤ 4 ^ k := Nat.pow_le_pow_left (by norm_num) _
      _ = 2 ^ (2 * k) := by rw [pow_mul]; norm_num
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
  have htwo (k : ℕ) (hk : k ≤ 2 * B) : 2 ^ k ≤ (2 : ℕ) ^ (4 * B) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  cases j with
  | ofNat k => exact ⟨hpow k h, htwo k h⟩
  | negSucc k => exact ⟨htwo (k + 1) h, hpow (k + 1) h⟩

end DeterministicInsertion
