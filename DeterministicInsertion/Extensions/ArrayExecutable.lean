module

public import DeterministicInsertion.Extensions.ArrayArithmetic

/-! The binary allocator uses ages as routing keys; the geometric proof's
finite sets and real-valued hierarchy are not part of the executable state. -/

@[expose] public section

namespace DeterministicInsertion.Extension

variable {α : Type*}

def recordAt (s : State α) (a : ℕ) : Entry α :=
  (s.entries.find? fun p => p.age = a).getD (Entry.root s.first)

def parentAge (p : Entry α) : ℕ := (p.parent.map Prod.snd).getD 0

def recordClimb (s : State α) (lo : ℤ) : ℕ → ℕ → ℕ
  | 0, a => a
  | k+1, a =>
    let c := recordClimb s lo k a
    let p := recordAt s c
    if p.At (lo + k + 1) then c else parentAge p

def recordAncestor (s : State α) (lo j : ℤ) (a : ℕ) : ℕ :=
  recordClimb s lo (j-lo).toNat a

def slotFraction (D : BinaryDistance) (left : Bool) (g : ℕ) (j : ℤ) : ℤ × ℕ :=
  let u := binaryScale j
  let v := binaryScale (j-g)
  let signed : ℤ := if left then -(D.num : ℤ) else D.num
  ((signed * u.den + 3 * u.num * D.den) * (2 * v.den), D.den * u.den * v.num)

theorem slotFraction_value (D : BinaryDistance) (left : Bool) (g : ℕ) (j : ℤ)
    (hD : 0 < D.den) :
    let a := slotFraction D left g j
    (a.1 : ℚ) / a.2 =
      ((if left then -D.value else D.value) + 3 * ratScale j) / (ratScale (j-g) / 2) := by
  have hu : ((binaryScale j).den : ℚ) ≠ 0 := by exact_mod_cast (binaryScale_den_pos j).ne'
  have hv : ((binaryScale (j-g)).den : ℚ) ≠ 0 := by exact_mod_cast (binaryScale_den_pos (j-g)).ne'
  have hv' : ((binaryScale (j-g)).num : ℚ) ≠ 0 := by
    exact_mod_cast (show (binaryScale (j-g)).num ≠ 0 by generalize j - (g : ℤ) = i; cases i <;> simp [binaryScale])
  have hd : (D.den : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
  cases left <;> simp only [slotFraction, ratScale, BinaryDistance.value, Bool.false_eq_true,
    ite_false, ite_true, Int.cast_mul, Int.cast_add, Int.cast_neg, Int.cast_natCast, Int.cast_ofNat,
    Nat.cast_mul] <;> field_simp

def rationalSlot (d : α → α → BinaryDistance) (g : ℕ) (j : ℤ) (p x : Entry α) : ℕ :=
  let a := slotFraction (d p.point x.point) (decide (x.before p)) g j
  (a.1 / (a.2 : ℤ)).toNat

def binaryRouting (d : α → α → BinaryDistance) (s : State α) (base : ℤ) (g : ℕ) : Routing ℕ where
  preferred := binaryPreferred g
  overflow := binaryOverflow g
  parent i := recordAncestor s (bandLevel base g i) (bandLevel base g (i+1))
  bin i u :=
    let j := bandLevel base g (i+1)
    let p := recordAncestor s (bandLevel base g i) j u
    min (binaryPreferred g - 1) (rationalSlot d g j (recordAt s p) (recordAt s u))

def binarySite (d : α → α → BinaryDistance) (s : State α) (x : α) : Entry α :=
  (s.entries.find? fun p => (d p.point x).num = 0).getD (Entry.root s.first)

def binaryCopies (d : α → α → BinaryDistance) (s : State α) (base : ℤ) (batch : List α) :
    List (CopyId ℕ) :=
  batch.zipIdx.map fun (x,i) =>
    let p := binarySite d s x
    ⟨recordAncestor s (min (p.birth.untopD 0) base) base p.age, i⟩

def binaryOccupied (d : α → α → BinaryDistance) (s : State α) (g N : ℕ) (j : ℤ)
    (batch : List α) : Layout α :=
  let h := binaryDepth g N
  let base := j - (g : ℤ) * h
  ((binaryRouting d s base g).sortedCells (binaryCopies d s base batch) h).filterMap fun a =>
    (batch[a.1.serial]?).map (a.2, ·)

section Refinement

open scoped Classical

variable [MetricSpace α] [DecidableEq α] {xs : List α} (P : Snapshot xs)

private theorem find_unique {β : Type*} {l : List β} {a : β} {test : β → Bool}
    (ha : a ∈ l) (ht : test a = true) (hu : ∀ b ∈ l, test b = true → b = a) :
    l.find? test = some a := by
  cases he : l.find? test with
  | none => exact ((List.find?_eq_none.mp he) a ha ht).elim
  | some b => rw [hu b (List.mem_of_find?_eq_some he) (List.find?_some he)]

namespace Snapshot

omit [DecidableEq α] in
theorem recordAt_eq (a : P.state.Node) : recordAt P.state a.val.age = a.val := by
  have hm := State.mem_records.mp a.2
  unfold recordAt
  rw [find_unique hm (by simp) (fun b hb he =>
    P.runs.distinct.ages_distinct b hb a.val hm (of_decide_eq_true he))]
  rfl

omit [DecidableEq α] in
theorem parentAge_eq (a : P.state.Node) :
    parentAge a.val = (P.tree.parent a).val.age := by
  by_cases ha : a = P.state.rootNode
  · subst a
    change 0 = (P.runs.distinct.recordParent P.state.rootNode).val.age
    rw [Runs.recordParent, dite_eq_right (not_not_intro rfl)]
    rfl
  · have he := congrArg Entry.parent (P.runs.distinct.record_edge ha).1
    change a.val.parent = some ((P.tree.parent a).val.point,(P.tree.parent a).val.age) at he
    simp [parentAge, he]

omit [DecidableEq α] in
theorem recordClimb_eq (lo : ℤ) (k : ℕ) (a : P.state.Node) :
    recordClimb P.state lo k a.val.age = (P.tree.climb lo k a).val.age := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [recordClimb, ih, recordAt_eq, LevelTree.climb]
    let p := P.tree.climb lo k a
    have he : p.val.At (lo + k + 1) ↔ P.tree.At (lo + k + 1) p :=
      P.runs.distinct.record_at p _
    change (if p.val.At (lo+k+1) then p.val.age else parentAge p.val) = _
    by_cases h : P.tree.At (lo+k+1) p
    · rw [ite_eq_left (he.mpr h), P.tree.up_self h]
    · rw [ite_eq_right (mt he.mp h), P.tree.up_parent h, parentAge_eq]

variable (d : α → α → BinaryDistance)
variable (hval : ∀ a b, ((d a b).value : ℝ) = dist a b)
variable (hden : ∀ a b, 0 < (d a b).den)

include hval hden

omit [DecidableEq α] in
theorem rationalSlot_eq (g : ℕ) (j : ℤ) (p x : P.state.Node) :
    rationalSlot d g j p.val x.val = preferredSlot P.tree g j p x := by
  simp only [rationalSlot, preferredSlot]
  rw [← Rat.floor_intCast_div_natCast, slotFraction_value _ _ _ _ (hden ..), ← Rat.floor_cast (α := ℝ)]
  push_cast
  simp only [ratScale_cast, signedDist]
  simp only [decide_eq_true_eq]
  change ⌊((↑(if x.val.before p.val then -(d p.val.point x.val.point).value
      else (d p.val.point x.val.point).value) : ℝ) + 3 * scale j) / (scale (j-g) / 2)⌋.toNat = _
  by_cases he : x.val.before p.val
  · have he' : P.tree.key x < P.tree.key p := he
    simp only [he, he', ite_true, Rat.cast_neg, hval]; rfl
  · have he' : ¬ P.tree.key x < P.tree.key p := he
    simp only [he, he', ite_false, hval]; rfl

noncomputable local instance (s : State α) : DecidableEq s.Node := Classical.decEq _

omit [DecidableEq α] in
theorem binaryRouting_hom (base : ℤ) (g : ℕ) :
    (groupedRouting P.tree base g).Hom (binaryRouting d P.state base g) P.tree.age := by
  refine ⟨P.tree.age_inj, binaryPreferred_eq g, binaryOverflow_eq g, ?_, ?_⟩
  · intro i p
    exact P.recordClimb_eq _ _ _
  · intro i p
    let j := bandLevel base g (i+1)
    let u := P.tree.ancestor (bandLevel base g i) j p
    have he : recordAncestor P.state (bandLevel base g i) j p.val.age = u.val.age :=
      P.recordClimb_eq _ _ _
    change min (binaryPreferred g - 1) (rationalSlot d g j
      (recordAt P.state (recordAncestor P.state (bandLevel base g i) j p.val.age))
      (recordAt P.state p.val.age)) = min (preferredCount g - 1) (preferredSlot P.tree g j u p)
    rw [he, P.recordAt_eq u, P.recordAt_eq p, binaryPreferred_eq, P.rationalSlot_eq d hval hden]

omit [DecidableEq α] in
theorem binarySite_eq (x : P.Request) :
    binarySite d P.state x.val = (P.site x).val := by
  let a := P.site x
  have he : a.val.point = x.val := P.site_point x
  unfold binarySite
  rw [find_unique (State.mem_records.mp a.2)]
  · rfl
  · apply decide_eq_true
    rw [binaryDistance_zero_iff _ (hden ..), hval, he, dist_self]
  · intro b hb hh
    have h := (binaryDistance_zero_iff _ (hden b.point x.val)).mp (of_decide_eq_true hh)
    rw [hval, dist_eq_zero, ← he] at h
    have he : (⟨b, State.mem_records.mpr hb⟩ : P.state.Node) = a := P.tree.point_inj h
    exact congrArg Subtype.val he

omit [DecidableEq α] in
theorem binaryCopies_eq (base : ℤ) (batch : List P.Request) :
    binaryCopies d P.state base (batch.map Subtype.val) =
      (arrivalCopies P.tree base (batch.map P.site)).map (CopyId.map P.tree.age) := by
  unfold binaryCopies arrivalCopies
  rw [List.zipIdx_map,List.zipIdx_map,List.map_map,List.map_map,List.map_map]
  apply List.map_congr_left
  intro a _
  apply CopyId.same
  · simp only [Function.comp_apply, Prod.map_fst, CopyId.map]
    rw [P.binarySite_eq d hval hden]
    exact P.recordClimb_eq _ _ _
  · rfl

theorem binaryOccupied_eq (g N : ℕ) (j : ℤ) (batch : List P.Request)
    (hj : P.offline.length < scale (j+1)) :
    binaryOccupied d P.state g N j (batch.map Subtype.val) = P.occupied g N j batch := by
  let h := batchDepth g N
  let base := j - (g : ℤ) * h
  let C := groupedRouting P.tree base g
  let L := arrivalCopies P.tree base (batch.map P.site)
  let D := binaryRouting d P.state base g
  let f := P.tree.age
  have H : C.Hom D f := P.binaryRouting_hom d hval hden base g
  have htop : ∀ a ∈ D.layer 0 h (L.map (CopyId.map f)), a.node = f P.tree.root := by
    intro a ha
    rw [H.layer_map] at ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    have ht := grouped_active P.tree base g (fun _ hx => arrivalCopies_at P.tree base _ hx) h b.node
      (C.mem_active.mpr ⟨b,hb,rfl⟩)
    have ht' : P.tree.At j b.node := by simpa [bandLevel,base] using ht
    change f b.node = f P.tree.root
    rw [P.only_root_high hj b.node ht']
  have hn := (arrivalCopies_nodup P.tree base (batch.map P.site)).map (CopyId.map_inj H.inj)
  have hQ : 0 < D.overflow := by
    change 0 < binaryOverflow g
    rw [binaryOverflow, Nat.pos_iff_ne_zero, ne_eq, Nat.ceil_eq_zero]
    have hpos : (0 : ℝ) < (2 * ratScale g : ℚ) := by push_cast; simp [scale_pos]
    exact not_le_of_gt (by exact_mod_cast hpos)
  have hbin (i : ℕ) (w : ℕ) : D.bin i w < D.preferred :=
    (min_le_left _ _).trans_lt (by
      change binaryPreferred g - 1 < binaryPreferred g
      rw [binaryPreferred_eq]
      have := preferredCount_positive g
      omega)
  unfold binaryOccupied Snapshot.occupied Snapshot.batchPlacements
  simp only [binaryDepth_eq, P.binaryCopies_eq d hval hden]
  change (D.sortedCells (L.map (CopyId.map f)) h).filterMap _ =
    (C.positions L h P.tree.root).filterMap _
  rw [D.sortedCells_eq _ _ _ hn htop hQ hbin, H.positions_map, List.filterMap_map]
  refine List.filterMap_congr fun a _ => ?_
  change ((batch.map Subtype.val)[a.1.serial]?).map (a.2, ·) = _
  rw [List.getElem?_map]
  cases batch[a.1.serial]? <;> rfl

end Snapshot

end Refinement

def distancePath (d : α → α → BinaryDistance) (a : α) : List α → BinaryDistance
  | [] => zeroDistance
  | b :: l => addDistance (d a b) (distancePath d b l)

def distanceCycle (d : α → α → BinaryDistance) : List α → BinaryDistance
  | [] => zeroDistance
  | a :: l => distancePath d a (l ++ [a])

theorem distancePath_den (d : α → α → BinaryDistance) (hden : ∀ a b, 0 < (d a b).den)
    (a : α) (l : List α) : 0 < (distancePath d a l).den := by
  induction l generalizing a with
  | nil => exact Nat.zero_lt_one
  | cons b l ih => exact addDistance_den (hden a b) (ih b)

theorem distanceCycle_den (d : α → α → BinaryDistance) (hden : ∀ a b, 0 < (d a b).den)
    (l : List α) : 0 < (distanceCycle d l).den := by
  cases l with
  | nil => exact Nat.zero_lt_one
  | cons a l => exact distancePath_den d hden a _

theorem distancePath_value [MetricSpace α] (d : α → α → BinaryDistance)
    (hval : ∀ a b, ((d a b).value : ℝ) = dist a b) (hden : ∀ a b, 0 < (d a b).den)
    (a : α) (l : List α) : ((distancePath d a l).value : ℝ) = pathFrom a l := by
  induction l generalizing a with
  | nil => simp [distancePath, zeroDistance, BinaryDistance.value, pathFrom]
  | cons b l ih =>
    rw [distancePath, addDistance_value (hden a b) (distancePath_den d hden b l), Rat.cast_add,
      hval, ih, pathFrom]

theorem distanceCycle_value [MetricSpace α] (d : α → α → BinaryDistance)
    (hval : ∀ a b, ((d a b).value : ℝ) = dist a b) (hden : ∀ a b, 0 < (d a b).den)
    (l : List α) : ((distanceCycle d l).value : ℝ) = listCycleLength l := by
  cases l with
  | nil => simp [distanceCycle, zeroDistance, BinaryDistance.value, listCycleLength]
  | cons a l => exact distancePath_value d hval hden a _

abbrev BinaryStreamState (α : Type*) := List α × Option (State α) × StreamState α

def binaryStreamStep (d : α → α → BinaryDistance) (g s : ℕ)
    (a : BinaryStreamState α) (x : α) : Option (BinaryStreamState α) :=
  match adaptiveBinaryStep d a.2.1 x with
  | some (some t) =>
    (binaryBand (distanceCycle d t.tour)).map fun band =>
      let xs := a.1 ++ [x]
      let read (b : Batch) := binaryOccupied d t g (b.capacity s) b.level (suffix xs b.used)
      (xs, some t, a.2.2.stepWith (binaryReservation g s) s read x band)
  | _ => none

def binaryStream (d : α → α → BinaryDistance) (g s : ℕ) (xs : List α) :
    Option (BinaryStreamState α) :=
  xs.foldl (fun a x => a.bind fun a => binaryStreamStep d g s a x)
    (some ([], none, StreamState.empty))

def binaryArray (d : α → α → BinaryDistance) (q n : ℕ) (xs : List α) : Option (Layout α) :=
  if n < binaryCutoff q then some (arrivalLayout xs)
  else
    let s := binaryGrowth n q
    (binaryStream d (7*q) s xs).map fun a => a.2.2.layoutWith (binaryReservation (7*q) s)

section StreamRefinement

open scoped Classical

variable [MetricSpace α] [DecidableEq α] (d : α → α → BinaryDistance)
variable (hval : ∀ a b, ((d a b).value : ℝ) = dist a b)
variable (hden : ∀ a b, 0 < (d a b).den)

include hval hden

private theorem rebuild_eq {xs : List α} (P : Snapshot xs) (hne : xs ≠ []) (g s : ℕ)
    (b : Batch) (hj : P.offline.length < scale (b.level+1)) :
    binaryOccupied d P.state g (b.capacity s) b.level (suffix xs b.used) = rebuildBatch g s xs b := by
  rw [rebuildBatch, dite_eq_left hne, ← suffixSites_values]
  have hs : P.state = (snapshot xs hne).state := Option.some.inj (P.core.symm.trans (snapshot xs hne).core)
  rw [hs]
  apply Snapshot.binaryOccupied_eq _ d hval hden
  rwa [(snapshot xs hne).offline_length, ← P.offline_length]

theorem binaryStream_eq {q n : ℕ} (hq : 0 < q) (hn : 0 < n) (xs : List α) :
    binaryStream d (7*q) (binaryGrowth n q) xs = some (xs, onlineCore xs, arrayState q n xs) := by
  rw [binaryGrowth_eq hn hq]
  let g := 7*q
  let s := epochGrowth n q
  induction xs using List.reverseRecOn with
  | nil =>
    rw [arrayState,List.reverseRecOn_nil]
    rfl
  | append_singleton ys x ih =>
    let zs := ys ++ [x]
    have hne : zs ≠ [] := by simp [zs]
    let P := snapshot zs hne
    have hcore : onlineStep (onlineCore ys) x = some P.state := by
      simpa only [zs, onlineCore, List.foldl_append, List.foldl_cons, List.foldl_nil] using P.core
    rw [binaryStream, List.foldl_append, List.foldl_cons, List.foldl_nil]
    change (binaryStream d g s ys).bind _ = _
    rw [ih, Option.bind_some, arrayState_snoc, P.core]
    unfold binaryStreamStep
    rw [adaptiveBinaryStep_eq d _ x hval hden, hcore]
    simp only [Option.map_some, binaryBand_eq _ (distanceCycle_den d hden _),
      distanceCycle_value d hval hden]
    have hband : scaleBand (listCycleLength P.state.tour) = guideBand zs := by
      rw [guideBand, guideLength, P.runs.tour,
        listCycleLength_expand zs P.state.tour (fun _ hx => P.points.mp hx)]
    rw [hband]
    change some (zs, some P.state, (arrayState q n ys).stepWith (binaryReservation g s) s _ x
      (guideBand zs)) = some (zs, some P.state, (arrayState q n ys).step g s _ x (guideBand zs))
    have hs : binaryReservation g s = reservation g s := funext (binaryReservation_eq g s)
    rw [hs, StreamState.step]
    congr 1
    apply congrArg (fun a => (zs, some P.state, a))
    apply StreamState.stepWith_congr
    intro b hj
    exact rebuild_eq d hval hden P hne g s b (by rw [P.offline_length]; exact (scaleBand_spec hj).2)

theorem binaryArray_eq {q n : ℕ} (hq : 0 < q) (hn : 0 < n) (xs : List α) :
    binaryArray d q n xs = some (arrayLayout q n xs) := by
  rw [binaryArray, binaryCutoff_eq, arrayLayout]
  split
  · rfl
  · dsimp only
    rw [binaryStream_eq d hval hden hq hn xs, binaryGrowth_eq hn hq]
    simp only [Option.map_some, StreamState.layoutWith, StreamState.offsetWith,
      StreamState.layout, StreamState.baseAddress,
      show binaryReservation (7*q) (epochGrowth n q) = reservation (7*q) (epochGrowth n q) from
        funext (binaryReservation_eq (7*q) (epochGrowth n q))]

end StreamRefinement

end DeterministicInsertion.Extension
