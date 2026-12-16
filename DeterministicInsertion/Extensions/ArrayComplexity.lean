module

public import DeterministicInsertion.Extensions.ArrayWork

/-!
The bit-cost model is the one used for the insertion guide: labels and distance
lookups are opaque, and integer operations use schoolbook arithmetic. For fixed
`q`, the rational constants depending only on `q` can be evaluated once.
-/

@[expose] public section

open Finset
open scoped BigOperators Classical

namespace DeterministicInsertion.Extension

def depthLimit (q n : ℕ) : ℕ := 2 * (q*n+1) + 1
def bandWidth (n B : ℕ) : ℕ := (B+1)*n + 1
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

def routeParentOps (n g : ℕ) : ℕ := 8*(n+1)*(g+1)

def routeBinOps (n g L : ℕ) : ℕ := routeParentOps n g + 16*(n+L+4)

def reservationOps (g i h : ℕ) : ℕ := 32*(i+1+(g+1)*(h+1)^2)

def binaryBatchOps {α : Type*} (d : α → α → BinaryDistance) (g s B : ℕ)
    (p : List α) (t : State α) (b : Batch) : ℕ :=
  let m := p.length
  let h := binaryDepth g (b.capacity s)
  let L := ascentLimit g B h b.level.natAbs
  let base := b.level - (g : ℤ)*h
  let l := binaryCopies d t base (suffix p b.used)
  let C := binaryRouting d t base g
  128*(m+1)^2*(L+1) + C.cellsOps 0 (routeParentOps m g) (routeBinOps m g L) h l

/-- Charges the open batch once and each currently reserved interval up to
four times (including sealing and reading the layout). The band scan has
`4*w+1` candidates, each with exponents of magnitude at most `2*w`. -/
def arrayStageOps {α : Type*} (d : α → α → BinaryDistance) (g s B : ℕ)
    (p : List α) (t : State α) (a : StreamState α) : ℕ :=
  let w := (distanceCycle d t.tour).width
  64*(w+1)^2 + 64*(p.length+1)^2 +
    4*((a.batches.map fun b => reservationOps g b.number (binaryDepth g (b.capacity s))).sum) +
    (a.batches.head?.map (binaryBatchOps d g s B p t)).getD 0

def wordLimit (q n B : ℕ) : ℕ :=
  let g := 7*q
  let H := depthLimit q n
  let W := bandWidth n B
  let L := ascentLimit g B H (2*W+1)
  64*(1 + B + W + L + (q+1)*(n+1) + (g+binaryRadix g+binaryRootCopies g+1)*(H+1))

/-- Word operations are bounded by schoolbook carry/shift additions and long
division. A division takes at most one comparison and subtraction per bit;
the factor also allows for a sign bit and Euclidean adjustment. -/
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

def stagePolynomial (q n B : ℕ) : ℕ :=
  let g := 7*q
  let H := depthLimit q n
  let W := bandWidth n B
  let L := ascentLimit g B H (2*W+1)
  64*(W+1)^2 + 64*(n+1)^2 + 4*(n*reservationOps g q H) +
    (128*(n+1)^2*(L+1) + (H+1)*Routing.layerOps n (routeParentOps n g) (routeBinOps n g L))

theorem binaryBatchOps_le {α : Type*} (d : α → α → BinaryDistance) (g s B : ℕ)
    (p : List α) (t : State α) (b : Batch) (n H J : ℕ) (hp : p.length ≤ n)
    (hH : binaryDepth g (b.capacity s) ≤ H) (hJ : b.level.natAbs ≤ J) :
    binaryBatchOps d g s B p t b ≤
      let L := ascentLimit g B H J
      128*(n+1)^2*(L+1) + (H+1)*Routing.layerOps n (routeParentOps n g) (routeBinOps n g L) := by
  unfold binaryBatchOps
  dsimp only
  have hlen : (binaryCopies d t (b.level - (g : ℤ)*binaryDepth g (b.capacity s)) (suffix p b.used)).length ≤ n := by
    simpa only [binaryCopies, List.length_map, List.length_zipIdx, suffix, List.length_drop] using
      ((Nat.sub_le p.length (p.length - b.used)).trans hp)
  refine (Nat.add_le_add (le_refl _) (Routing.cellsOps_le _ _ _ _ _ _ n hlen)).trans ?_
  simp only [Routing.layerOps, routeParentOps, routeBinOps, ascentLimit]
  gcongr

section Polynomial

private theorem sumMap_le {α : Type*} (l : List α) (f : α → ℕ) (u : ℕ)
    (h : ∀ a ∈ l, f a ≤ u) : (l.map f).sum ≤ l.length * u := by
  induction l with
  | nil => simp
  | cons a r ih =>
    simpa only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul, Nat.add_comm] using
      Nat.add_le_add (h a List.mem_cons_self) (ih (fun b hb => h b (List.mem_cons_of_mem _ hb)))

private theorem batches_length_le (l : List Batch) (h : ∀ b ∈ l, 0 < b.used) :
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

theorem arrayStageOps_le {q n B : ℕ} (hq : 0 < q) (hn : 0 < n) {p : List α} {t : State α}
    (hc : onlineCore p = some t) (hp : p.length ≤ n)
    (hB : ∀ a ∈ p, ∀ b ∈ p, (d a b).width ≤ B) :
    arrayStageOps d (7*q) (binaryGrowth n q) B p t (arrayState q n p) ≤ stagePolynomial q n B := by
  let a := arrayState q n p
  let g := 7*q
  let s := binaryGrowth n q
  let H := depthLimit q n
  let W := bandWidth n B
  let L := ascentLimit g B H (2*W+1)
  have hv : a.Valid g s q p := by
    rw [show s = epochGrowth n q from binaryGrowth_eq hn hq]
    exact arrayState_valid hq hn hp
  obtain ⟨hw,hj⟩ := guideBand_abs d hval hden hc B hB n hp
  have hb (b : Batch) (hb : b ∈ a.batches) : b.number ≤ q := (hv.schedule.2.1 b hb).2.1
  have hdepth (b : Batch) (hm : b ∈ a.batches) := batchDepth_limit hn hq (hb b hm)
  have hnum : a.batches.length ≤ n := by
    have he := hv.size
    have h := batches_length_le a.batches (fun b hm => (hv.schedule.2.1 b hm).2.2.1)
    omega
  have hsum : (a.batches.map fun b => reservationOps g b.number
      (binaryDepth g (b.capacity s))).sum ≤ n*reservationOps g q H := by
    refine (sumMap_le _ _ _ (fun b hm => ?_)).trans (Nat.mul_le_mul_right _ hnum)
    unfold reservationOps
    gcongr
    · exact hb _ hm
    · exact hdepth _ hm
  have hread : (a.batches.head?.map (binaryBatchOps d g s B p t)).getD 0 ≤
      128*(n+1)^2*(L+1) + (H+1)*Routing.layerOps n (routeParentOps n g) (routeBinOps n g L) := by
    cases he : a.batches with
    | nil => simp
    | cons b r =>
      have hm : b ∈ a.batches := he ▸ List.mem_cons_self
      have he' : guideBand p = some b.level := by rw [hv.level,he]; rfl
      exact binaryBatchOps_le d g s B p t b n H (2*W+1) hp (hdepth b hm) (hj _ he')
  change 64*((distanceCycle d t.tour).width+1)^2 + 64*(p.length+1)^2 + 4*_ + _ ≤
    64*(W+1)^2 + 64*(n+1)^2 + 4*_ + _
  gcongr

/-- A complete pass charges the guide and the array work on the same prefixes.
The history and guide state in each charge equal the state used by `binaryStream`
(`binaryStream_eq`); this definition does not charge a separate recomputation
of each prefix. -/
noncomputable def arrayPrefixWork (q n B : ℕ) (xs : List α) : ℕ :=
  let g := 7*q
  let s := binaryGrowth n q
  prefixWork xs B + wordCells (wordLimit q n B) *
    (16*(q+1)*(n+1) + ∑ i : Fin xs.length,
      let p := xs.take (i.val+1)
      (onlineCore p).elim 0 fun t => arrayStageOps d g s B p t (arrayState q n p))

def arrayPolynomial (q n B : ℕ) : ℕ :=
  n * updatePolynomial n B + wordCells (wordLimit q n B) *
    (16*(q+1)*(n+1) + n * stagePolynomial q n B)

theorem arrayPrefixWork_polynomial {q n B : ℕ} (hq : 0 < q) (hn : 0 < n) {xs : List α}
    (hlen : xs.length ≤ n) (hB : ∀ a ∈ xs, ∀ b ∈ xs, (d a b).width ≤ B) :
    arrayPrefixWork d q n B xs ≤ arrayPolynomial q n B := by
  have hGuide := (actual_prefix_work_polynomial xs B).trans
    (show xs.length * updatePolynomial xs.length B ≤ n * updatePolynomial n B by
      unfold updatePolynomial; gcongr)
  have hcore (i : Fin xs.length) :
      let p := xs.take (i.val+1)
      (onlineCore p).elim 0 (fun t => arrayStageOps d (7*q) (binaryGrowth n q) B p t (arrayState q n p))
        ≤ stagePolynomial q n B := by
    dsimp only
    let p := xs.take (i.val+1)
    have hp : p.length ≤ n := (by simp [p,List.length_take] : p.length ≤ xs.length).trans hlen
    change (onlineCore p).elim 0 _ ≤ _
    cases he : onlineCore p with
    | none => exact Nat.zero_le _
    | some t =>
      exact arrayStageOps_le d hval hden hq hn he hp (fun a ha b hb =>
        hB a ((List.take_sublist ..).subset ha) b ((List.take_sublist ..).subset hb))
  have hSum : (∑ i : Fin xs.length,
      (onlineCore (xs.take (i.val+1))).elim 0 (fun t =>
        arrayStageOps d (7*q) (binaryGrowth n q) B (xs.take (i.val+1)) t (arrayState q n (xs.take (i.val+1)))))
      ≤ n * stagePolynomial q n B := calc
    _ ≤ ∑ _ : Fin xs.length, stagePolynomial q n B := sum_le_sum fun i _ => hcore i
    _ = xs.length * stagePolynomial q n B := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hlen
  unfold arrayPrefixWork arrayPolynomial
  exact Nat.add_le_add hGuide (Nat.mul_le_mul_left _ (Nat.add_le_add_left hSum _))

end Polynomial

end DeterministicInsertion.Extension
