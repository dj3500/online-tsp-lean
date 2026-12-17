module

public import DeterministicInsertion.Extensions.Grouped
public import DeterministicInsertion.Extensions.Pieces

/-! Lemma lem:disorder (Disordered groups): the children of all disordered groups are paid for
by the detours that the path of the guide makes through the groups. -/

@[expose] public section

open scoped BigOperators Classical

namespace DeterministicInsertion.Extension

/-- `K_dis = 15 F^2`, where `F = r_g`. -/
noncomputable def disorderConstant (g : ℕ) : ℝ := 15 * scale g ^ 2

variable {V Y : Type*} [PseudoMetricSpace Y]

/-- `T_j`: the union of the disordered groups `B_j(p)`, `p ∈ Net_j`. -/
noncomputable def disorderedChildren [Fintype V] (T : LevelTree V Y) (g : ℕ) (j : ℤ) : Finset V :=
  Finset.univ.filter fun x => T.At (j - g) x ∧ ¬ BlockOrdered T g j (T.ancestor (j - g) j x)

theorem mem_disorderedChildren [Fintype V] {T : LevelTree V Y} {g : ℕ} {j : ℤ} {x : V} :
    x ∈ disorderedChildren T g j ↔ T.At (j - g) x ∧ ¬ BlockOrdered T g j (T.ancestor (j - g) j x) := by
  simp [disorderedChildren]

/-- `E_B = plen(B) - d(a,p) - d(p,b)`, where `a` and `b` are the first and the last entry of
`B`; for an empty list, `a = b = p`. -/
noncomputable def detour (pt : V → Y) (B : List V) (p : V) : ℝ :=
  linearLength (B.map pt) - dist (pt (B.headD p)) (pt p) - dist (pt p) (pt (B.getLastD p))

private theorem pathFrom_le_dist_add (a b : Y) (l : List Y) :
    pathFrom a l ≤ dist a b + pathFrom b l := by
  cases l with
  | nil => simp [pathFrom]
  | cons x l =>
    simp only [pathFrom]
    linarith [dist_triangle a b x]

private theorem linearLength_le_pathFrom (y : Y) (l : List Y) : linearLength l ≤ pathFrom y l := by
  cases l with
  | nil => exact le_rfl
  | cons a l =>
    change pathFrom a l ≤ dist y a + pathFrom a l
    linarith [dist_nonneg (x := y) (y := a)]

private theorem pathFrom_headD (y : Y) (l : List Y) : pathFrom (l.headD y) l = linearLength l := by
  cases l with
  | nil => rfl
  | cons a l => simp [pathFrom, linearLength]

private theorem pathFrom_flatMap_detours (pt : V → Y) (B : V → List V) (C : List V)
    (hne : ∀ p ∈ C, B p ≠ []) (y : Y) :
    pathFrom y (C.map pt) + (C.map fun p => detour pt (B p) p).sum ≤
      pathFrom y ((C.flatMap B).map pt) := by
  induction C generalizing y with
  | nil => simp [pathFrom]
  | cons p C ih =>
    obtain ⟨a, t, hB⟩ := List.exists_cons_of_ne_nil (hne p List.mem_cons_self)
    have ih' := ih (fun q hq => hne q (List.mem_cons_of_mem _ hq)) (pt (t.getLastD a))
    have hd : detour pt (B p) p = pathFrom (pt a) (t.map pt) - dist (pt a) (pt p) -
        dist (pt p) (pt (t.getLastD a)) := by
      simp only [detour, hB, List.map_cons, linearLength, List.headD_cons, List.getLastD_cons]
    have hr : pathFrom y (((p :: C).flatMap B).map pt) = dist y (pt a) + pathFrom (pt a) (t.map pt) +
        pathFrom (pt (t.getLastD a)) ((C.flatMap B).map pt) := by
      rw [List.flatMap_cons, hB, List.map_append, List.map_cons, List.cons_append, pathFrom,
        pathFrom_append_last, List.getLastD_map, add_assoc]
    rw [hr]
    simp only [List.map_cons, List.sum_cons, pathFrom]
    rw [hd]
    linarith [pathFrom_le_dist_add (pt p) (pt (t.getLastD a)) (C.map pt), dist_triangle y (pt a) (pt p)]

/-- Replacing the stretch of every group `B p`, `p ∈ C`, of the path through the concatenation
of the groups by the path from its first entry through `p` to its last entry shortens the path
by `∑_p E_{B p}`, and the result is at least as long as the path through `C`. -/
theorem linearLength_flatMap_detours (pt : V → Y) (B : V → List V) (C : List V)
    (hne : ∀ p ∈ C, B p ≠ []) :
    linearLength (C.map pt) + (C.map fun p => detour pt (B p) p).sum ≤
      linearLength ((C.flatMap B).map pt) := by
  cases C with
  | nil => simp [linearLength]
  | cons p C =>
    let y := (((p :: C).flatMap B).map pt).headD (pt p)
    have h := pathFrom_flatMap_detours pt B (p :: C) hne y
    rw [pathFrom_headD] at h
    linarith [linearLength_le_pathFrom y ((p :: C).map pt)]

/-- A path through `l` from its first to its last entry is at least as long as the path from the
first entry of `l` through a sublist `s` to the last entry of `l`. -/
theorem linearLength_sublist_ends (pt : V → Y) {s l : List V} (h : s.Sublist l) (p : V) :
    linearLength ((l.headD p :: (s ++ [l.getLastD p])).map pt) ≤ linearLength (l.map pt) := by
  cases l with
  | nil =>
    rw [List.sublist_nil.mp h]
    simp [linearLength, pathFrom]
  | cons a t =>
    have hs : (a :: (s ++ [t.getLastD a])).Sublist (a :: ((a :: t) ++ [t.getLastD a])) :=
      (h.append (List.Sublist.refl _)).cons_cons a
    simp only [List.headD_cons, List.getLastD_cons]
    refine (linearLength_sublist (hs.map pt)).trans (le_of_eq ?_)
    simp only [List.map_cons, List.map_append, List.cons_append, linearLength, pathFrom, dist_self,
      zero_add, pathFrom_append_last, List.getLastD_map, List.map_nil, add_zero]

private theorem headD_eq_or_mem (B : List V) (p : V) : B.headD p = p ∨ B.headD p ∈ B := by
  cases B with
  | nil => exact Or.inl rfl
  | cons c t => exact Or.inr List.mem_cons_self

private theorem getLastD_eq_or_mem (B : List V) (p : V) : B.getLastD p = p ∨ B.getLastD p ∈ B := by
  cases B with
  | nil => exact Or.inl rfl
  | cons c t => exact Or.inr (by rw [List.getLastD_cons]; exact List.getLastD_mem_cons)

variable (T : LevelTree V Y)

/-- Two lists of nodes that are strictly sorted in the order of the guide and have the same
members are equal. -/
theorem keySorted_eq {l r : List V} (hl : l.Pairwise fun a b => T.key a < T.key b)
    (hr : r.Pairwise fun a b => T.key a < T.key b) (h : ∀ x, x ∈ l ↔ x ∈ r) : l = r := by
  have hnd {s : List V} (hs : s.Pairwise fun a b => T.key a < T.key b) : s.Nodup :=
    hs.imp fun hab he => by subst he; exact lt_irrefl _ hab
  exact List.Perm.eq_of_pairwise (fun _ _ _ _ hab hba => absurd (hab.trans hba) (lt_irrefl _)) hl hr
    ((List.perm_ext_iff_of_nodup (hnd hl) (hnd hr)).mpr h)

theorem keySorted_sublist {s l : List V} (hs : s.Pairwise fun a b => T.key a < T.key b)
    (hl : l.Pairwise fun a b => T.key a < T.key b) (hsub : ∀ x ∈ s, x ∈ l) : s.Sublist l := by
  have he : l.filter (fun x => x ∈ s) = s := keySorted_eq T (hl.sublist List.filter_sublist) hs
    fun x => by
      rw [List.mem_filter, decide_eq_true_eq]
      exact ⟨fun h => h.2, fun h => ⟨hsub x h, h⟩⟩
  rw [← he]
  exact List.filter_sublist

theorem guide_strict {guide : List V} (hgN : guide.Nodup)
    (hgOrder : guide.Pairwise fun a b => T.key a ≤ T.key b) :
    guide.Pairwise fun a b => T.key a < T.key b :=
  (hgOrder.and hgN).imp fun h => lt_of_le_of_ne h.1 fun he => h.2 (T.key_inj he)

/-- A path through distinct nodes of `Net_k` has `|l| - 1` edges, each longer than `r_k`. -/
theorem separated_path_length {k : ℤ} {l : List V} (hl : l.Nodup) (hk : ∀ x ∈ l, T.At k x) :
    ((l.length : ℝ) - 1) * scale k ≤ linearLength (l.map T.point) := by
  induction l with
  | nil => simp [linearLength, (scale_pos k).le]
  | cons x l ih =>
    have ih' := ih hl.of_cons fun z hz => hk z (List.mem_cons_of_mem _ hz)
    cases l with
    | nil => simp [linearLength, pathFrom]
    | cons y l =>
      have hxy : x ≠ y := fun he => (List.nodup_cons.mp hl).1 (he ▸ List.mem_cons_self)
      have hs := T.separated k x y hxy (hk x List.mem_cons_self) (hk y (by simp))
      simp only [List.map_cons, List.length_cons, linearLength, pathFrom] at ih' ⊢
      push_cast at ih' ⊢
      linarith

/-- The path through three nodes `x ≺ y ≺ z` of a list that is sorted in the order of the guide,
from the first to the last entry of the list. -/
theorem three_nodes_path {B : List V} (hB : B.Pairwise fun a b => T.key a < T.key b) {x y z : V}
    (hx : x ∈ B) (hy : y ∈ B) (hz : z ∈ B) (hxy : T.key x < T.key y) (hyz : T.key y < T.key z)
    (p : V) :
    dist (T.point (B.headD p)) (T.point x) + dist (T.point x) (T.point y) +
      dist (T.point y) (T.point z) + dist (T.point z) (T.point (B.getLastD p)) ≤
      linearLength (B.map T.point) := by
  have hs : [x, y, z].Sublist B :=
    keySorted_sublist T (by simp [hxy, hyz, hxy.trans hyz]) hB (by simp [hx, hy, hz])
  have h := linearLength_sublist_ends T.point hs p
  have he : linearLength ((B.headD p :: ([x, y, z] ++ [B.getLastD p])).map T.point) =
      dist (T.point (B.headD p)) (T.point x) + dist (T.point x) (T.point y) +
        dist (T.point y) (T.point z) + dist (T.point z) (T.point (B.getLastD p)) := by
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, linearLength,
      pathFrom, add_zero, add_assoc]
  linarith

variable (guide : List V)

/-- The nodes of `Net_i`, in the order of the guide. -/
noncomputable def netList (i : ℤ) : List V := guide.filter fun x => T.At i x

/-- `P_i`: the length of the path that visits the nodes of `Net_i` in the order of the guide. -/
noncomputable def netPath (i : ℤ) : ℝ := linearLength ((netList T guide i).map T.point)

/-- The group `B_j(p)`, in the order of the guide. -/
noncomputable def groupList (g : ℕ) (j : ℤ) (p : V) : List V :=
  guide.filter fun u => InBlock T p j (j - g) u

/-- `E_B` for the group `B = B_j(p)`. -/
noncomputable def groupDetour (g : ℕ) (j : ℤ) (p : V) : ℝ := detour T.point (groupList T guide g j p) p

/-- Leaving out points does not lengthen a path: `P_{i'} ≤ P_i` for `i ≤ i'`. -/
theorem netPath_antitone : Antitone (netPath T guide) := fun i i' hii' =>
  linearLength_sublist ((List.monotone_filter_right guide fun x hx => by
    simp only [decide_eq_true_eq] at hx ⊢
    exact hx.of_le hii').map T.point)

/-- Leaving out points does not lengthen a path: `P_i ≤ L`. -/
theorem netPath_le_cycle (i : ℤ) : netPath T guide i ≤ listCycleLength (guide.map T.point) :=
  (linearLength_sublist (List.filter_sublist.map T.point)).trans (linearLength_le_cycle _)

variable {T guide}

theorem mem_groupList (hall : ∀ p, p ∈ guide) {g : ℕ} {j : ℤ} {p x : V} :
    x ∈ groupList T guide g j p ↔ InBlock T p j (j - g) x := by
  simp [groupList, hall]

theorem self_inBlock {g : ℕ} {j : ℤ} {p : V} (hp : T.At j p) : InBlock T p j (j - g) p :=
  ⟨hp.of_le (by omega), T.ancestor_self (by omega) hp⟩

/-- By Lemma lem:refinement, the groups `B_j(p)`, `p ∈ Net_j`, are contiguous stretches of
`Net_{j-g}` in the order of the guide, and they appear in the order of their nodes `p`. -/
theorem netList_eq_flatMap_groups (hgN : guide.Nodup) (hall : ∀ p, p ∈ guide)
    (hgOrder : guide.Pairwise fun a b => T.key a ≤ T.key b) (g : ℕ) (j : ℤ) :
    netList T guide (j - g) = (netList T guide j).flatMap (groupList T guide g j) := by
  have hs := guide_strict T hgN hgOrder
  have hk : j - (g : ℤ) ≤ j := by omega
  refine keySorted_eq T (hs.sublist List.filter_sublist) ?_ fun x => ?_
  · refine List.pairwise_flatMap.mpr ⟨fun p _ => hs.sublist List.filter_sublist, ?_⟩
    refine (hs.sublist List.filter_sublist).imp_of_mem fun {p q} _ _ hpq x hx y hy => ?_
    have hx' := (mem_groupList hall).mp hx
    have hy' := (mem_groupList hall).mp hy
    by_contra hn
    have h := T.ancestor_mono (j := j) hy'.1 hx'.1 (not_lt.mp hn)
    rw [hx'.2, hy'.2] at h
    exact (not_le_of_gt hpq) h
  · rw [List.mem_flatMap]
    simp only [netList, List.mem_filter, decide_eq_true_eq, mem_groupList hall]
    constructor
    · rintro ⟨hx, hxk⟩
      exact ⟨T.ancestor (j - g) j x, ⟨hall _, T.ancestor_at hk hxk⟩, hxk, rfl⟩
    · rintro ⟨p, _, hB⟩
      exact ⟨hall x, hB.1⟩

/-- *The detours of one level* (proof of Lemma lem:disorder (Disordered groups)). Replacing the
stretch of every group `B` in the path through `Net_{j-g}` by the path `a, p, b` gives a path that
visits `Net_j` in the order of the guide, so `∑_B E_B ≤ P_{j-g} - P_j`. -/
theorem level_detours [Fintype V] (hgN : guide.Nodup) (hall : ∀ p, p ∈ guide)
    (hgOrder : guide.Pairwise fun a b => T.key a ≤ T.key b) (g : ℕ) (j : ℤ) :
    ∑ p ∈ Finset.univ.filter (fun p => T.At j p), groupDetour T guide g j p ≤
      netPath T guide (j - g) - netPath T guide j := by
  have hC : (netList T guide j).toFinset = Finset.univ.filter (fun p => T.At j p) := by
    ext p
    simp [netList, hall]
  have hne (p : V) (hp : p ∈ netList T guide j) : groupList T guide g j p ≠ [] := by
    have hpj : T.At j p := of_decide_eq_true (List.mem_filter.mp hp).2
    exact List.ne_nil_of_mem ((mem_groupList hall).mpr (self_inBlock hpj))
  have h := linearLength_flatMap_detours T.point (groupList T guide g j) (netList T guide j) hne
  rw [← netList_eq_flatMap_groups hgN hall hgOrder g j] at h
  have hnd : (netList T guide j).Nodup := hgN.filter _
  rw [← hC, List.sum_toFinset _ hnd]
  unfold netPath groupDetour
  linarith

/-- `E_B ≥ 0` by the triangle inequality. -/
theorem groupDetour_nonneg (hall : ∀ p, p ∈ guide) {g : ℕ} {j : ℤ} {p : V} (hp : T.At j p) :
    0 ≤ groupDetour T guide g j p := by
  have h := linearLength_sublist_ends T.point
    (List.singleton_sublist.mpr ((mem_groupList hall).mpr (self_inBlock (g := g) hp))) p
  have he : linearLength (((groupList T guide g j p).headD p ::
      ([p] ++ [(groupList T guide g j p).getLastD p])).map T.point) =
      dist (T.point ((groupList T guide g j p).headD p)) (T.point p) +
        dist (T.point p) (T.point ((groupList T guide g j p).getLastD p)) := by
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, linearLength,
      pathFrom, add_zero]
  unfold groupDetour detour
  linarith

/-- The preferred slots have width `r_{j-g}/2`: a signed distance that is larger by at least
`r_{j-g}/2` gives a larger slot. -/
theorem preferredSlot_lt_of_gap {g : ℕ} {j : ℤ} {p u v : V} (hu : InBlock T p j (j - g) u)
    (hgap : signedDist T p u + scale (j - g) / 2 ≤ signedDist T p v) :
    preferredSlot T g j p u < preferredSlot T g j p v := by
  have hw : 0 < scale (j - g) / 2 := half_pos (scale_pos _)
  have hd := hu.dist (show j - (g : ℤ) ≤ j by omega)
  have habs := signedDist_abs T p u
  have h₀ : 0 ≤ (signedDist T p u + 3 * scale j) / (scale (j - g) / 2) :=
    div_nonneg (by linarith [neg_abs_le (signedDist T p u), scale_pos (j - g)]) hw.le
  have h₁ : (signedDist T p u + 3 * scale j) / (scale (j - g) / 2) + 1 ≤
      (signedDist T p v + 3 * scale j) / (scale (j - g) / 2) := by
    rw [div_add_one hw.ne', div_le_div_iff_of_pos_right hw]
    linarith
  have hfl : ⌊(signedDist T p u + 3 * scale j) / (scale (j - g) / 2)⌋ <
      ⌊(signedDist T p v + 3 * scale j) / (scale (j - g) / 2)⌋ := by
    have h' : ⌊(signedDist T p u + 3 * scale j) / (scale (j - g) / 2)⌋ + 1 ≤
        ⌊(signedDist T p v + 3 * scale j) / (scale (j - g) / 2)⌋ := by
      apply Int.le_floor.mpr
      push_cast
      linarith [Int.floor_le ((signedDist T p u + 3 * scale j) / (scale (j - g) / 2))]
    omega
  exact (Int.toNat_lt_toNat ((Int.floor_nonneg.mpr h₀).trans_lt hfl)).mpr hfl

/-- *A disordered group makes a large detour* (proof of Lemma lem:disorder (Disordered groups)):
`E_B > r_{j-g}/2` for a disordered group `B = B_j(p)`. -/
theorem disordered_large_detour (hgN : guide.Nodup) (hall : ∀ p, p ∈ guide)
    (hgOrder : guide.Pairwise fun a b => T.key a ≤ T.key b) {g : ℕ} {j : ℤ} {p : V}
    (hp : T.At j p) (hno : ¬ BlockOrdered T g j p) :
    scale (j - g) / 2 < groupDetour T guide g j p := by
  obtain ⟨u, v, hu, hv, huv, hslot⟩ : ∃ u v, InBlock T p j (j - g) u ∧ InBlock T p j (j - g) v ∧
      T.key u < T.key v ∧ preferredSlot T g j p v ≤ preferredSlot T g j p u := by
    simpa only [BlockOrdered, not_forall, not_lt, exists_prop] using hno
  have hB : (groupList T guide g j p).Pairwise fun a b => T.key a < T.key b :=
    (guide_strict T hgN hgOrder).sublist List.filter_sublist
  have hmem {x : V} (hx : InBlock T p j (j - g) x) : x ∈ groupList T guide g j p :=
    (mem_groupList hall).mpr hx
  have hpB : InBlock T p j (j - g) p := self_inBlock hp
  have hsep : scale (j - g) < dist (T.point u) (T.point v) :=
    T.separated _ u v (fun he => lt_irrefl _ (he ▸ huv)) hu.1 hv.1
  have hgap : ¬ (signedDist T p u + scale (j - g) / 2 ≤ signedDist T p v) :=
    fun h => not_lt_of_ge hslot (preferredSlot_lt_of_gap hu h)
  unfold groupDetour detour
  rcases lt_or_ge (T.key p) (T.key u) with hpu | hup
  · have hsu : signedDist T p u = dist (T.point p) (T.point u) := ite_eq_right (not_lt.mpr hpu.le)
    have hsv : signedDist T p v = dist (T.point p) (T.point v) :=
      ite_eq_right (not_lt.mpr (hpu.trans huv).le)
    rw [hsu, hsv, not_le] at hgap
    have h := three_nodes_path T hB (hmem hpB) (hmem hu) (hmem hv) hpu huv p
    linarith [dist_triangle (T.point p) (T.point v) (T.point ((groupList T guide g j p).getLastD p))]
  · rcases lt_or_ge (T.key v) (T.key p) with hvp | hpv
    · have hsu : signedDist T p u = -dist (T.point p) (T.point u) := ite_eq_left (huv.trans hvp)
      have hsv : signedDist T p v = -dist (T.point p) (T.point v) := ite_eq_left hvp
      rw [hsu, hsv, not_le] at hgap
      have h := three_nodes_path T hB (hmem hu) (hmem hv) (hmem hpB) huv hvp p
      linarith [dist_triangle (T.point ((groupList T guide g j p).headD p)) (T.point u) (T.point p),
        dist_comm (T.point p) (T.point u), dist_comm (T.point p) (T.point v)]
    · exfalso
      have hsv : signedDist T p v = dist (T.point p) (T.point v) := ite_eq_right (not_lt.mpr hpv)
      have hsu : signedDist T p u = -dist (T.point p) (T.point u) := by
        rcases hup.lt_or_eq with h | h
        · exact ite_eq_left h
        · rw [T.key_inj h]
          simp [signedDist]
      apply hgap
      rw [hsu, hsv]
      linarith [dist_triangle (T.point u) (T.point p) (T.point v), dist_comm (T.point p) (T.point u),
        scale_pos (j - g)]

/-- The size of a group (proof of Lemma lem:disorder (Disordered groups)): the path through
`B = B_j(p)` has `|B| - 1` edges, each longer than `r_{j-g}`, and all nodes of `B` are within
distance `3 r_j` of `p` (Lemma lem:ancestors), so `(|B| - 1) r_{j-g} ≤ E_B + 6 r_j`. -/
theorem group_size_bound (hgN : guide.Nodup) (hall : ∀ p, p ∈ guide) {g : ℕ} {j : ℤ} {p : V}
    (hp : T.At j p) :
    ((groupList T guide g j p).length - 1 : ℝ) * scale (j - g) ≤
      groupDetour T guide g j p + 6 * scale j := by
  have hin (x : V) (hx : x = p ∨ x ∈ groupList T guide g j p) : InBlock T p j (j - g) x := by
    rcases hx with rfl | hx
    · exact self_inBlock hp
    · exact (mem_groupList hall).mp hx
  have hlen : ((groupList T guide g j p).length - 1 : ℝ) * scale (j - g) ≤
      linearLength ((groupList T guide g j p).map T.point) :=
    separated_path_length T (hgN.filter _) fun x hx => (hin x (Or.inr hx)).1
  have hk : j - (g : ℤ) ≤ j := by omega
  have ha := (hin _ (headD_eq_or_mem (groupList T guide g j p) p)).dist hk
  have hb := (hin _ (getLastD_eq_or_mem (groupList T guide g j p) p)).dist hk
  unfold groupDetour detour
  linarith [scale_pos (j - g), dist_comm (T.point p) (T.point ((groupList T guide g j p).headD p))]

theorem one_le_scale (g : ℕ) : 1 ≤ scale (g : ℤ) := by
  have h := scale_strictMono.monotone (Int.natCast_nonneg g)
  simpa [scale] using h

/-- *Together* (proof of Lemma lem:disorder (Disordered groups)): a disordered group
`B = B_j(p)` satisfies `r_j |B| ≤ 15 F^2 E_B`. -/
theorem disordered_group_weight (hgN : guide.Nodup) (hall : ∀ p, p ∈ guide)
    (hgOrder : guide.Pairwise fun a b => T.key a ≤ T.key b) {g : ℕ} {j : ℤ} {p : V}
    (hp : T.At j p) (hno : ¬ BlockOrdered T g j p) :
    scale j * (groupList T guide g j p).length ≤ disorderConstant g * groupDetour T guide g j p := by
  have hE := disordered_large_detour hgN hall hgOrder hp hno
  have hn := group_size_bound hgN hall (g := g) hp
  have hF := one_le_scale g
  have hR : scale j = scale (g : ℤ) * scale (j - g) := by rw [← scale_add]; congr 1; ring
  have hh := scale_pos (j - g)
  have hF₀ : (0 : ℝ) ≤ scale (g : ℤ) := by linarith
  have hE₀ : 0 ≤ groupDetour T guide g j p := by linarith
  have h₁ := mul_le_mul_of_nonneg_left hn hF₀
  have h₂ := mul_le_mul_of_nonneg_left
    (show scale (j - g) ≤ 2 * groupDetour T guide g j p by linarith) hF₀
  have h₃ := mul_le_mul_of_nonneg_left h₂ hF₀
  have h₄ := mul_le_mul_of_nonneg_right (show scale (g : ℤ) ≤ scale (g : ℤ) ^ 2 by nlinarith) hE₀
  rw [hR] at h₁ ⊢
  unfold disorderConstant
  linarith

/-- Summing over the disordered groups at level `j` (proof of Lemma lem:disorder (Disordered
groups)): `r_j |T_j| ≤ 15 F^2 (P_{j-g} - P_j)`. -/
theorem level_disorder_weight [Fintype V] (hgN : guide.Nodup) (hall : ∀ p, p ∈ guide)
    (hgOrder : guide.Pairwise fun a b => T.key a ≤ T.key b) (g : ℕ) (j : ℤ) :
    scale j * (disorderedChildren T g j).card ≤
      disorderConstant g * (netPath T guide (j - g) - netPath T guide j) := by
  let D := Finset.univ.filter fun p => T.At j p ∧ ¬ BlockOrdered T g j p
  have hcard : ((disorderedChildren T g j).card : ℝ) =
      ∑ p ∈ D, ((groupList T guide g j p).length : ℝ) := by
    rw [Finset.card_eq_sum_card_fiberwise (f := T.ancestor (j - g) j) (t := D) ?_]
    · push_cast
      refine Finset.sum_congr rfl fun p hp => ?_
      have hp' := (Finset.mem_filter.mp hp).2.2
      have hnd : (groupList T guide g j p).Nodup := hgN.filter _
      rw [← List.toFinset_card_of_nodup hnd]
      congr 2
      ext x
      simp only [Finset.mem_filter, mem_disorderedChildren, List.mem_toFinset, mem_groupList hall]
      constructor
      · rintro ⟨⟨hx, _⟩, he⟩
        exact ⟨hx, he⟩
      · rintro ⟨hx, he⟩
        exact ⟨⟨hx, he ▸ hp'⟩, he⟩
    · intro x hx
      obtain ⟨hxk, hxno⟩ := mem_disorderedChildren.mp (Finset.mem_coe.mp hx)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, T.ancestor_at (by omega) hxk, hxno⟩
  have hK : 0 ≤ disorderConstant g := by unfold disorderConstant; positivity
  calc scale j * ((disorderedChildren T g j).card : ℝ)
      = ∑ p ∈ D, scale j * ((groupList T guide g j p).length : ℝ) := by
        rw [hcard, Finset.mul_sum]
    _ ≤ ∑ p ∈ D, disorderConstant g * groupDetour T guide g j p :=
        Finset.sum_le_sum fun p hp => disordered_group_weight hgN hall hgOrder
          (Finset.mem_filter.mp hp).2.1 (Finset.mem_filter.mp hp).2.2
    _ ≤ ∑ p ∈ Finset.univ.filter (fun p => T.At j p), disorderConstant g * groupDetour T guide g j p :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2.1⟩)
          fun p hp _ => mul_nonneg hK (groupDetour_nonneg hall (Finset.mem_filter.mp hp).2)
    _ = disorderConstant g * ∑ p ∈ Finset.univ.filter (fun p => T.At j p), groupDetour T guide g j p :=
        (Finset.mul_sum ..).symm
    _ ≤ disorderConstant g * (netPath T guide (j - g) - netPath T guide j) :=
        mul_le_mul_of_nonneg_left (level_detours hgN hall hgOrder g j) hK

/-- *All levels* (proof of Lemma lem:disorder (Disordered groups)). If the intervals `(j-g, j]`,
`j ∈ I`, are pairwise disjoint and `P` is nonincreasing, then the sum of `P_{j-g} - P_j` over
`j ∈ I` is at most the total decrease of `P`, which is at most `L` if `0 ≤ P ≤ L`. -/
theorem sum_level_drops {P : ℤ → ℝ} (hP : Antitone P) (h₀ : ∀ i, 0 ≤ P i) {L : ℝ}
    (hL : ∀ i, P i ≤ L) (g : ℕ) (I : Finset ℤ)
    (hdis : (↑I : Set ℤ).PairwiseDisjoint fun j => Finset.Ioc (j - (g : ℤ)) j) :
    ∑ j ∈ I, (P (j - g) - P j) ≤ L := by
  have key (s : Finset ℤ) : (↑s : Set ℤ).PairwiseDisjoint (fun j => Finset.Ioc (j - (g : ℤ)) j) →
      ∀ m, (∀ j ∈ s, j ≤ m) → ∑ j ∈ s, (P (j - g) - P j) ≤ L - P m := by
    refine Finset.induction_on_max s ?_ ?_
    · intro _ m _
      simp only [Finset.sum_empty]
      linarith [hL m]
    · intro a s hlt ih hd m hm
      have ha : a ∉ s := fun h => lt_irrefl a (hlt a h)
      rw [Finset.sum_insert ha]
      have hs (x : ℤ) (hx : x ∈ s) : x ≤ a - g := by
        by_contra! hgt
        have hxa := hlt x hx
        have hdj : Disjoint (Finset.Ioc (x - (g : ℤ)) x) (Finset.Ioc (a - (g : ℤ)) a) :=
          hd (by simp [hx]) (by simp) (ne_of_lt hxa)
        exact Finset.disjoint_left.mp hdj (Finset.mem_Ioc.mpr ⟨by omega, le_rfl⟩)
          (Finset.mem_Ioc.mpr ⟨hgt, hxa.le⟩)
      have h := ih (hd.subset (by simp [Finset.coe_insert])) (a - g) hs
      have hma : P m ≤ P a := hP (hm a (Finset.mem_insert_self a s))
      linarith
  obtain ⟨m, hm⟩ := I.bddAbove
  linarith [key I hdis m fun j hj => hm (Finset.mem_coe.mpr hj), h₀ m]

/-- **Lemma lem:disorder (Disordered groups).** Let `I` be a finite set of levels such that the
intervals `(j-g, j]`, `j ∈ I`, are pairwise disjoint. For `j ∈ I`, let `T_j` be the union of the
disordered groups `B_j(p)`, `p ∈ Net_j`. Then `∑_{j ∈ I} r_j |T_j| ≤ K_dis L` with
`K_dis = 15 F^2`. Here `guide` lists every node once, in the order of the guide, and `L` is at
least the length of the tour of the guide. -/
theorem disordered_weight [Fintype V] (T : LevelTree V Y) (g : ℕ) (guide : List V)
    (hgN : guide.Nodup) (hall : ∀ p, p ∈ guide)
    (hgOrder : guide.Pairwise fun a b => T.key a ≤ T.key b)
    {L : ℝ} (hL : listCycleLength (guide.map T.point) ≤ L) (I : Finset ℤ)
    (hdis : (↑I : Set ℤ).PairwiseDisjoint fun j => Finset.Ioc (j - (g : ℤ)) j) :
    ∑ j ∈ I, scale j * (disorderedChildren T g j).card ≤ disorderConstant g * L := by
  have hK : 0 ≤ disorderConstant g := by unfold disorderConstant; positivity
  calc ∑ j ∈ I, scale j * ((disorderedChildren T g j).card : ℝ)
      ≤ ∑ j ∈ I, disorderConstant g * (netPath T guide (j - g) - netPath T guide j) :=
        Finset.sum_le_sum fun j _ => level_disorder_weight hgN hall hgOrder g j
    _ = disorderConstant g * ∑ j ∈ I, (netPath T guide (j - g) - netPath T guide j) :=
        (Finset.mul_sum ..).symm
    _ ≤ disorderConstant g * L :=
        mul_le_mul_of_nonneg_left (sum_level_drops (netPath_antitone T guide)
          (fun i => linearLength_nonneg _) (fun i => (netPath_le_cycle T guide i).trans hL) g I hdis) hK

end DeterministicInsertion.Extension
