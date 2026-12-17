module

public import DeterministicInsertion.Extensions.FiniteSample
public import DeterministicInsertion.Orientation

/-!
# A closed walk with short steps through a finite sample

For the bilateral flatness numbers we need a closed `1`-Lipschitz curve that passes through a
finite sample `V` of a connected space `Y`, such that every point of `Y` and every point of the
curve are close to `V`. We modify the proof of Lemma `lem:sample-tour` (`finite_sample_tour`):
instead of inserting a new point `v'` into the tour right after a point `v` with `d(v, v') ≤ 2u`,
we insert the detour `v → v' → v` (`exists_detour`). The result is a closed walk through `V` (a
cyclic sequence in which points may repeat; an `OfflineTour V` allows repetitions) all of whose
steps have length at most `2u` (`exists_short_step_tour`), so every point of its tour curve is
within `u` of a point of `V` (`short_steps_near_vertex`). Its length is at most `4u(|V| - 1)`,
hence at most `8 H¹(Y)`. This is Lemma `lem:sample-walk` (A walk through a finite sample,
`exists_sample_walk`), for every finite `u`-separated sample, including the empty sample and
samples with one point.

The private helper lemmas `closedBall_measure_lower'`, `separated_card_le_measure`,
`exists_sample_net`, and `exists_close_pair_across` repeat the (private) steps of the proof of
`finite_sample_tour` in `FiniteSample.lean`.
-/

@[expose] public section

open Set MeasureTheory
open scoped BigOperators Classical

namespace DeterministicInsertion.Extension

variable {Y : Type*} [MetricSpace Y]

section Net

variable [MeasurableSpace Y] [BorelSpace Y]

/-- *Balls are heavy* (proof of Lemma `lem:sample-tour`): in a connected space, if
`r ≤ d(v, w)` then `H¹(B(v, r)) ≥ r`, since the `1`-Lipschitz map `d(·, v)` maps the ball onto a
set containing `[0, r]`. -/
private theorem closedBall_measure_lower' (hY : IsPreconnected (univ : Set Y)) {v w : Y} {r : ℝ}
    (hw : r ≤ dist w v) : ENNReal.ofReal r ≤ μH[1] (Metric.closedBall v r) := by
  let f := fun y : Y => dist y v
  have hl : LipschitzWith 1 f := LipschitzWith.dist_left v
  have hI : Icc 0 r ⊆ f '' Metric.closedBall v r := by
    intro x hx
    have hin : x ∈ Icc (f v) (f w) := ⟨by simpa [f] using hx.1, hx.2.trans hw⟩
    obtain ⟨u, _, hu⟩ :=
      hY.intermediate_value (mem_univ v) (mem_univ w) hl.continuous.continuousOn hin
    exact ⟨u, show f u ≤ r by rw [hu]; exact hx.2, hu⟩
  calc
    ENNReal.ofReal r = μH[1] (Icc 0 r) := by rw [hausdorffMeasure_real, Real.volume_Icc, sub_zero]
    _ ≤ μH[1] (f '' Metric.closedBall v r) := measure_mono hI
    _ ≤ _ := by
      simpa using
        hl.hausdorffMeasure_image_le (by norm_num : (0 : ℝ) ≤ 1) (Metric.closedBall v r)

/-- *Separated sets are small* (proof of Lemma `lem:sample-tour`): a `u`-separated finite set
`V` with at least two points in a connected space satisfies `|V| · u/2 ≤ H¹(Y)`, since the balls
`B(v, u/2)` are disjoint and each has measure at least `u/2`. -/
private theorem separated_card_le_measure (hY : IsPreconnected (univ : Set Y))
    (hH : μH[1] (univ : Set Y) ≠ ⊤) {u : ℝ} (hu : 0 < u) (V : Finset Y)
    (hcard : 1 < V.card) (hV : (↑V : Set Y).Pairwise fun x y => u < dist x y) :
    (V.card : ℝ) * (u / 2) ≤ (μH[1] (univ : Set Y)).toReal := by
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hcard
  let B := fun v : Y => Metric.closedBall v (u / 2)
  have hlow (v : Y) (hv : v ∈ V) : ENNReal.ofReal (u / 2) ≤ μH[1] (B v) := by
    by_cases h : a = v
    · subst v
      exact closedBall_measure_lower' hY (w := b) (by linarith [hV hb ha hab.symm])
    · exact closedBall_measure_lower' hY (w := a) (by linarith [hV ha hv h])
  have hdis : (↑V : Set Y).PairwiseDisjoint B := by
    intro v hv w hw h
    refine Set.disjoint_left.mpr fun x hx hy => ?_
    have ht := dist_triangle v x w
    rw [dist_comm v x] at ht
    have hx' : dist x v ≤ u / 2 := hx
    have hy' : dist x w ≤ u / 2 := hy
    linarith [hV hv hw h]
  have hsum : ∑ v ∈ V, ENNReal.ofReal (u / 2) ≤ μH[1] (univ : Set Y) :=
    (Finset.sum_le_sum hlow).trans (by
      rw [← measure_biUnion_finset hdis (fun _ _ => Metric.isClosed_closedBall.measurableSet)]
      exact measure_mono (subset_univ _))
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity), Finset.sum_const,
    nsmul_eq_mul] at hsum
  exact (ENNReal.ofReal_le_iff_le_toReal hH).mp hsum

/-- **A maximal separated extension** (proof of Lemma `lem:sample-tour`). Let `Y` be connected with
`H¹(Y) < ∞`, let `u > 0`, and let `S` be a `u`-separated finite set. Then there is a `u`-separated
finite set `V ⊇ S` such that the closed balls `B(v, u)`, `v ∈ V`, cover `Y`. Take `V` of maximum
cardinality; it exists since the cardinality of a `u`-separated set is at most `1` or bounded by
`separated_card_le_measure`, and it covers by maximality. -/
private theorem exists_sample_net (hY : IsPreconnected (univ : Set Y))
    (hH : μH[1] (univ : Set Y) ≠ ⊤) {u : ℝ} (hu : 0 < u) (S : Finset Y)
    (hsep : (↑S : Set Y).Pairwise fun x y => u < dist x y) :
    ∃ V : Finset Y, S ⊆ V ∧ (↑V : Set Y).Pairwise (fun x y => u < dist x y) ∧
      ∀ x : Y, ∃ v ∈ V, dist x v ≤ u := by
  let P := fun n : ℕ => ∃ V : Finset Y, V.card = n ∧ S ⊆ V ∧
    (↑V : Set Y).Pairwise fun x y => u < dist x y
  let B := ⌈2 * (μH[1] (univ : Set Y)).toReal / u⌉₊ + 1
  have hB (V : Finset Y) (hs : (↑V : Set Y).Pairwise fun x y => u < dist x y) : V.card ≤ B := by
    by_cases hV : 1 < V.card
    · have h := separated_card_le_measure hY hH hu V hV hs
      have hc : (V.card : ℝ) ≤ 2 * (μH[1] (univ : Set Y)).toReal / u :=
        (le_div_iff₀ hu).mpr (by linarith)
      have h' : V.card ≤ ⌈2 * (μH[1] (univ : Set Y)).toReal / u⌉₊ := by
        exact_mod_cast hc.trans (Nat.le_ceil _)
      omega
    · omega
  have hP : P S.card := ⟨S, rfl, fun _ h => h, hsep⟩
  obtain ⟨V, hV, hSV, hs⟩ := Nat.findGreatest_spec (P := P) (hB S hsep) hP
  refine ⟨V, hSV, hs, fun x => ?_⟩
  by_contra! h
  have hx : x ∉ V := fun hx => (not_lt_of_ge hu.le) (by simpa using h x hx)
  have his : (↑(insert x V) : Set Y).Pairwise (fun a b => u < dist a b) := by
    rw [Finset.coe_insert, Set.pairwise_insert]
    exact ⟨hs, fun y hy _ => ⟨h y hy, by rw [dist_comm]; exact h y hy⟩⟩
  have hi : S ⊆ insert x V := hSV.trans (Finset.subset_insert _ _)
  have hmax := Nat.le_findGreatest (P := P) (hB (insert x V) his) ⟨_, rfl, hi, his⟩
  rw [Finset.card_insert_of_notMem hx, hV] at hmax
  omega

end Net

/-- *Close pairs across a partition* (proof of Lemma `lem:sample-tour`): if the closed balls
`B(v, u)`, `v ∈ V`, cover the connected space `Y`, and `A` is a nonempty proper subset of `V`,
then some `a ∈ A` and `b ∈ V \ A` satisfy `d(a, b) ≤ 2u`. -/
private theorem exists_close_pair_across (hY : IsPreconnected (univ : Set Y)) {u : ℝ} (hu : 0 ≤ u)
    {V : Finset Y} (hcover : ∀ x : Y, ∃ v ∈ V, dist x v ≤ u)
    {A : Finset Y} (hne : A.Nonempty) (hrest : (V \ A).Nonempty) :
    ∃ a ∈ A, ∃ b ∈ V \ A, dist a b ≤ 2 * u := by
  let B := fun (W : Finset Y) => ⋃ w ∈ W, Metric.closedBall w u
  have hc (W : Finset Y) : IsClosed (B W) :=
    isClosed_biUnion_finset fun _ _ => Metric.isClosed_closedBall
  have hcov : (univ : Set Y) ⊆ B A ∪ B (V \ A) := by
    intro x _
    obtain ⟨v, hv, hx⟩ := hcover x
    by_cases ha : v ∈ A
    · exact Or.inl (mem_iUnion₂.mpr ⟨v, ha, hx⟩)
    · exact Or.inr (mem_iUnion₂.mpr ⟨v, Finset.mem_sdiff.mpr ⟨hv, ha⟩, hx⟩)
  by_contra! h
  have hdis : (univ : Set Y) ∩ (B A ∩ B (V \ A)) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.mp hx.2.1
    obtain ⟨b, hb, hxb⟩ := mem_iUnion₂.mp hx.2.2
    have ht := dist_triangle a x b
    rw [dist_comm a x] at ht
    exact (not_le_of_gt (h a ha b hb)) (ht.trans (by
      change dist x a ≤ u at hxa
      change dist x b ≤ u at hxb
      linarith))
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp hY _ _ (hc _) (hc _) hcov hdis with
    hno | hno
  · obtain ⟨b, hb⟩ := hrest
    exact notMem_empty b (hdis ▸ ⟨mem_univ b, hno (mem_univ b),
      mem_iUnion₂.mpr ⟨b, hb, by simpa using hu⟩⟩)
  · obtain ⟨a, ha⟩ := hne
    exact notMem_empty a (hdis ▸ ⟨mem_univ a, mem_iUnion₂.mpr ⟨a, ha, by simpa using hu⟩,
      hno (mem_univ a)⟩)

section Detour

variable {α : Type*} [PseudoMetricSpace α]

omit [PseudoMetricSpace α] in
/-- Inserting the detour `a → b → a` right after an occurrence of `a` in a path adds the two steps
`(a, b)` and `(b, a)`, and no other steps. -/
theorem walkEdges_detour (c a b : α) (L₁ L₂ : List α) {e : α × α}
    (he : e ∈ walkEdges c (L₁ ++ a :: b :: a :: L₂)) :
    e ∈ walkEdges c (L₁ ++ a :: L₂) ∨ e = (a, b) ∨ e = (b, a) := by
  induction L₁ generalizing c with
  | nil =>
    simp only [List.nil_append, walkEdges, List.mem_cons] at he ⊢
    rcases he with h | h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · exact Or.inl (Or.inr h)
  | cons x L₁ ih =>
    simp only [List.cons_append, walkEdges, List.mem_cons] at he ⊢
    rcases he with h | h
    · exact Or.inl (Or.inl h)
    · rcases ih x h with h' | h'
      · exact Or.inl (Or.inr h')
      · exact Or.inr h'

/-- Inserting the detour `a → b → a` increases the length of a path by `2 d(a, b)`. -/
theorem pathFrom_detour (c a b : α) (L₁ L₂ : List α) :
    pathFrom c (L₁ ++ a :: b :: a :: L₂) = pathFrom c (L₁ ++ a :: L₂) + 2 * dist a b := by
  induction L₁ generalizing c with
  | nil =>
    simp only [List.nil_append, pathFrom]
    rw [dist_comm b a]
    ring
  | cons x L₁ ih =>
    simp only [List.cons_append, pathFrom, ih]
    ring

/-- **A detour in a closed walk.** In the closed walk `first, rest, first` through the points of
`first :: rest`, insert the detour `a → b → a` after an occurrence of a point `a`. The new walk
visits `b` and the old points, its steps are the old steps together with `(a, b)` and `(b, a)`,
and its length grows by `2 d(a, b)`. -/
theorem exists_detour (first : α) (rest : List α) {a : α} (ha : a ∈ first :: rest) (b : α) :
    ∃ rest' : List α, (∀ x, x ∈ first :: rest' ↔ x = b ∨ x ∈ first :: rest) ∧
      (∀ e ∈ walkEdges first (rest' ++ [first]),
        e ∈ walkEdges first (rest ++ [first]) ∨ e = (a, b) ∨ e = (b, a)) ∧
      pathFrom first (rest' ++ [first]) = pathFrom first (rest ++ [first]) + 2 * dist a b := by
  rcases List.mem_cons.mp ha with rfl | ha'
  · refine ⟨b :: a :: rest, fun x => ?_, fun e he => ?_, ?_⟩
    · simp only [List.mem_cons]
      tauto
    · simp only [List.cons_append, walkEdges, List.mem_cons] at he
      rcases he with h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
      · exact Or.inl h
    · simp only [List.cons_append, pathFrom]
      rw [dist_comm b a]
      ring
  · obtain ⟨R₁, R₂, rfl⟩ := List.append_of_mem ha'
    refine ⟨R₁ ++ a :: b :: a :: R₂, fun x => ?_, fun e he => ?_, ?_⟩
    · simp only [List.mem_cons, List.mem_append]
      tauto
    · simp only [List.append_assoc, List.cons_append] at he ⊢
      exact walkEdges_detour first a b R₁ (R₂ ++ [first]) he
    · simp only [List.append_assoc, List.cons_append]
      exact pathFrom_detour first a b R₁ (R₂ ++ [first])

/-- Every point of the tour curve of a closed walk whose steps have length at most `2u` is within
`u` of a point of the walk: it lies on the segment of a step, at distance at most half the step
length from one of its endpoints. -/
theorem short_steps_near_vertex {S : Finset α} (P : OfflineTour S) {u : ℝ} (hu : 0 ≤ u)
    (hstep : ∀ e ∈ walkEdges P.first P.closedTail, dist e.1 e.2 ≤ 2 * u)
    {t : ℝ} (ht : t ∈ Icc 0 P.length) :
    ∃ v ∈ S, dist (P.walk t) (distanceVertex S v) ≤ u := by
  rcases walkFrom_on_edge S P.first P.closedTail ht with ⟨z, hz, heq⟩ | ⟨e, he, w, hw, heq⟩
  · refine ⟨z, P.mem_closedTail hz, ?_⟩
    change dist (walkFrom S P.first P.closedTail t) _ ≤ u
    rw [heq, dist_self]
    exact hu
  · have hmem := mem_walkEdges he
    have hd := hstep e he
    by_cases hhalf : w ≤ dist e.1 e.2 / 2
    · refine ⟨e.1, P.mem_closedTail hmem.1, ?_⟩
      change dist (walkFrom S P.first P.closedTail t) _ ≤ u
      rw [heq]
      have h := distanceEdge_lipschitz S e.1 e.2 w 0
      rw [distanceEdge_left, sub_zero, abs_of_nonneg hw.1] at h
      linarith
    · refine ⟨e.2, P.mem_closedTail hmem.2, ?_⟩
      change dist (walkFrom S P.first P.closedTail t) _ ≤ u
      rw [heq]
      have h := distanceEdge_lipschitz S e.1 e.2 w (dist e.1 e.2)
      rw [distanceEdge_right, abs_of_nonpos (sub_nonpos.mpr hw.2)] at h
      linarith

end Detour

/-- **A closed walk with short steps through a covering set.** Let `Y` be connected, `u ≥ 0`, and
let `V` be a nonempty finite set such that the closed balls `B(v, u)`, `v ∈ V`, cover `Y`. Then
there is a closed walk through `V` (an `OfflineTour V`, in which points may repeat) all of whose
steps have length at most `2u`, of length at most `4u(|V| - 1)`.

Start with a single point of `V`. As long as some point of `V` is not on the walk, apply
`exists_close_pair_across` to the set of points on the walk, and insert the detour `v → v' → v`
after an occurrence of the resulting point `v` (`exists_detour`); this adds two steps of length
`d(v, v') ≤ 2u`. -/
theorem exists_short_step_tour (hY : IsPreconnected (univ : Set Y)) {u : ℝ} (hu : 0 ≤ u)
    {V : Finset Y} (hV : V.Nonempty) (hcover : ∀ x : Y, ∃ v ∈ V, dist x v ≤ u) :
    ∃ P : OfflineTour V, (∀ e ∈ walkEdges P.first P.closedTail, dist e.1 e.2 ≤ 2 * u) ∧
      P.length ≤ 4 * u * (V.card - 1 : ℕ) := by
  have extend (k : ℕ) (first : Y) (rest : List Y) (hs : (first :: rest).toFinset ⊆ V)
      (hk : (V \ (first :: rest).toFinset).card = k)
      (hst : ∀ e ∈ walkEdges first (rest ++ [first]), dist e.1 e.2 ≤ 2 * u) :
      ∃ rest' : List Y, (first :: rest').toFinset = V ∧
        (∀ e ∈ walkEdges first (rest' ++ [first]), dist e.1 e.2 ≤ 2 * u) ∧
        pathFrom first (rest' ++ [first]) ≤ pathFrom first (rest ++ [first]) + 4 * u * k := by
    induction k generalizing rest with
    | zero =>
      have he := Finset.card_eq_zero.mp hk
      exact ⟨rest, Finset.Subset.antisymm hs (Finset.sdiff_eq_empty_iff_subset.mp he), hst,
        by simp⟩
    | succ k ih =>
      have hA : (first :: rest).toFinset.Nonempty := ⟨first, by simp⟩
      have hrest := Finset.card_pos.mp (by omega : 0 < (V \ (first :: rest).toFinset).card)
      obtain ⟨a, ha, b, hb, hdist⟩ := exists_close_pair_across hY hu hcover hA hrest
      obtain ⟨rest₁, hmem₁, hst₁, hlen₁⟩ := exists_detour first rest (List.mem_toFinset.mp ha) b
      have hb' := Finset.mem_sdiff.mp hb
      have hset : (first :: rest₁).toFinset = insert b (first :: rest).toFinset := by
        ext x
        simp only [Finset.mem_insert, List.mem_toFinset]
        exact hmem₁ x
      have hk₁ : (V \ (first :: rest₁).toFinset).card = k := by
        rw [hset, Finset.sdiff_insert, Finset.card_erase_of_mem hb, hk]
        rfl
      have hst' : ∀ e ∈ walkEdges first (rest₁ ++ [first]), dist e.1 e.2 ≤ 2 * u := by
        intro e he
        rcases hst₁ e he with h | rfl | rfl
        · exact hst e h
        · exact hdist
        · rw [dist_comm]; exact hdist
      obtain ⟨rest', hV', hst'', hlen'⟩ :=
        ih rest₁ (hset ▸ Finset.insert_subset hb'.1 hs) hk₁ hst'
      refine ⟨rest', hV', hst'', ?_⟩
      push_cast
      linarith
  obtain ⟨v, hv⟩ := hV
  have hk : (V \ (v :: ([] : List Y)).toFinset).card = V.card - 1 := by
    rw [show (v :: ([] : List Y)).toFinset = {v} by simp, Finset.sdiff_singleton_eq_erase,
      Finset.card_erase_of_mem hv]
  obtain ⟨rest, hV', hst, hlen⟩ := extend (V.card - 1) v [] (by simpa using hv) hk
    (by simp [walkEdges, dist_self, hu])
  let P : OfflineTour V := ⟨v, rest, fun x => by rw [← List.mem_toFinset, hV']⟩
  refine ⟨P, hst, ?_⟩
  change pathFrom v (rest ++ [v]) ≤ _
  simpa [pathFrom] using hlen

/-- **Lemma `lem:sample-walk` (A walk through a finite sample).** Let `Y` be a connected metric
space with `H = H¹(Y) < ∞`, let `u > 0`, and let `S ⊆ Y` be a finite `u`-separated set (possibly
empty or a single point). Then there are a finite set `V ⊇ S` such that every point of `Y` is
within distance `u` of `V`, and a closed walk `P` that visits all points of `V` (an
`OfflineTour V`, in which points may repeat), whose steps have length at most `2u` and whose
length is at most `8H`. By `short_steps_near_vertex`, every point of the tour curve of `P` is
within `u` of (the image of) a point of `V`.

Proof. `exists_sample_net` gives a `u`-separated finite set `V ⊇ S` whose balls `B(v, u)` cover
`Y`; it is nonempty since `Y` is. `exists_short_step_tour` gives the walk, of length at most
`4u(|V| - 1)`. This is `0` if `|V| = 1`, and otherwise at most `4u|V| ≤ 8H`
(`separated_card_le_measure`). -/
theorem exists_sample_walk [MeasurableSpace Y] [BorelSpace Y]
    (hY : IsConnected (univ : Set Y)) (hH : μH[1] (univ : Set Y) ≠ ⊤) {u : ℝ} (hu : 0 < u)
    (S : Finset Y) (hsep : (↑S : Set Y).Pairwise fun x y => u < dist x y) :
    ∃ V : Finset Y, S ⊆ V ∧ (∀ x : Y, ∃ v ∈ V, dist x v ≤ u) ∧
      ∃ P : OfflineTour V, (∀ e ∈ walkEdges P.first P.closedTail, dist e.1 e.2 ≤ 2 * u) ∧
        P.length ≤ 8 * (μH[1] (univ : Set Y)).toReal := by
  obtain ⟨V, hSV, hVsep, hcover⟩ := exists_sample_net hY.isPreconnected hH hu S hsep
  obtain ⟨y, -⟩ := hY.nonempty
  obtain ⟨v, hv, -⟩ := hcover y
  obtain ⟨P, hst, hlen⟩ := exists_short_step_tour hY.isPreconnected hu.le ⟨v, hv⟩ hcover
  refine ⟨V, hSV, hcover, P, hst, hlen.trans ?_⟩
  by_cases hV : 1 < V.card
  · have hcard := separated_card_le_measure hY.isPreconnected hH hu V hV hVsep
    have hcast : ((V.card - 1 : ℕ) : ℝ) ≤ V.card := by exact_mod_cast Nat.sub_le V.card 1
    nlinarith [mul_le_mul_of_nonneg_left hcast hu.le]
  · rw [show V.card - 1 = 0 by omega, Nat.cast_zero, mul_zero]
    positivity

end DeterministicInsertion.Extension
