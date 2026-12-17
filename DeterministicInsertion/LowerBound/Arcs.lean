module

public import DeterministicInsertion.LowerBound.Space

/-!
# Arcs: a lower bound on every tour through the input

Let `T` be a tour through the input `input ρ` (a permutation of it). Its vertices cut it into
`m` *arcs*: each arc goes from a vertex `a` through `k ≥ 0` midpoints to the next vertex `b` of
the tour (cyclically). We show that every tour is long unless many of its arcs join vertices
that are close on `H_ρ`.

* `path_bound`: along a path with distinct consecutive points `x₀, …, xₙ`, every step `(x, y)`
  has `d2 x y ≥ x.hub + y.hub - 2` (`hub_add_hub_le`), and a step that reaches the hub value
  `x.hub + y.hub` exceeds this lower bound by `2`. If no step does, every step is short and
  hence follows the subdivided cycle (`d2_eq_cycDist_of_lt`), so by the triangle inequality the
  path is at least as long as the cyclic distance between its endpoints.
* `arc_bound` (**arc lemma**): an arc from the vertex `a` through `k` midpoints to the vertex `b`,
  with twice its length `D`, satisfies `D ≥ 2 k + 2`, or `D ≥ 2 k` and
  `cycDist m (ρ a) (ρ b) ≤ k`. Indeed, the hub weights along the arc sum to `4 k + 2` over its
  `k + 1` steps, so `D ≥ (4 k + 2) - 2 (k + 1) = 2 k`, with `D ≥ 2 k + 2` if some step goes
  through the hub. Otherwise the arc follows the subdivided cycle, so
  `2 cycDist m (ρ a) (ρ b) ≤ D` (a vertex at the position `p` is at the position `2 p` of the
  subdivided cycle); if moreover `D ≤ 2 k + 1`, then `cycDist m (ρ a) (ρ b) ≤ k`.
* `arc_bound_scaled`: hence, for every natural number `s ≥ 1`, the length `D / 2` of the arc
  satisfies `D / 2 + k / s + [cycDist m (ρ a) (ρ b) ≤ s] ≥ k + 1`: if `D < 2 k + 2`, then
  `D ≥ 2 k` and `a` and `b` are at most `k` edges apart on `H_ρ`, so either they are at most `s`
  edges apart, or `k > s` and `k / s ≥ 1`.
* `tour_bound`: summing over the `m` arcs, whose numbers `k` of midpoints add up to `m`, every
  tour `T` through the input has length at least `2 m - m / s - Y_ρ(π)`, where `π` is the
  sequence of the vertices of `T`, in the order of `T`, and `Y_ρ(π) = cyclicClosePairs s ρ π` is
  the number of cyclically consecutive pairs `(a, b)` of `π` with `cycDist m (ρ a) (ρ b) ≤ s`.
  This is stated in natural numbers, multiplied by `2 s`.
-/

@[expose] public section

open Equiv

namespace DeterministicInsertion.LowerBound

open Point

universe u

variable {m : ℕ} {ρ : Perm (Fin m)}

/-- The sum of `x.hub + y.hub` over the steps `(x, y)` of the path from `a` through `l`. -/
def hubSum (a : Point.{u} m ρ) : List (Point.{u} m ρ) → ℕ
  | [] => 0
  | b :: l => a.hub + b.hub + hubSum b l

/-- **Paths.** Let `x, l₁, …, lₙ` be a path with distinct consecutive points and `D = pathD2 x l`
(twice its length). Every step `(y, z)` has `d2 y z ≥ y.hub + z.hub - 2`, so
`D + 2 n ≥ hubSum x l`. A step with `d2 y z = y.hub + z.hub` exceeds this bound by `2`; so if
`D + 2 n < hubSum x l + 2`, all steps are short, follow the subdivided cycle, and `D` is at least
the cyclic distance between the endpoints of the path. -/
theorem path_bound {x : Point.{u} m ρ} {l : List (Point.{u} m ρ)}
    (h : (x :: l).IsChain (· ≠ ·)) :
    hubSum x l ≤ pathD2 x l + 2 * l.length ∧
      (pathD2 x l + 2 * l.length < hubSum x l + 2 →
        cycDist (2 * m) x.pos (l.getLastD x).pos ≤ pathD2 x l) := by
  induction l generalizing x with
  | nil => simp [hubSum, pathD2]
  | cons y l ih =>
    rw [List.isChain_cons_cons] at h
    obtain ⟨ih₁, ih₂⟩ := ih h.2
    have h₁ := hub_add_hub_le h.1
    have h₂ := d2_le_hub x y
    have h₃ := cycDist_triangle (pos_lt x) (pos_lt y) (pos_lt (l.getLastD y))
    simp only [hubSum, pathD2, List.length_cons, List.getLastD_cons]
    refine ⟨by omega, fun hlt => ?_⟩
    have h₄ := d2_eq_cycDist_of_lt (by omega : d2 x y < x.hub + y.hub)
    have h₅ := ih₂ (by omega)
    omega

/-- Along a path from `x` through midpoints to a vertex, the hub weights sum to
`x.hub + 4 k + 1`, where `k` is the number of midpoints. -/
theorem hubSum_arc (x : Point.{u} m ρ) {M : List (Point.{u} m ρ)}
    (hM : ∀ w ∈ M, w.asVertex = none) (b : Fin m) :
    hubSum x (M ++ [vertex b]) = x.hub + 4 * M.length + 1 := by
  induction M generalizing x with
  | nil => simp [hubSum]
  | cons w M ih =>
    have hw := hub_of_asVertex_eq_none (hM w List.mem_cons_self)
    simp only [List.cons_append, hubSum, ih w fun w' hw' => hM w' (List.mem_cons_of_mem _ hw'),
      hw, List.length_cons]
    omega

/-- **Arc lemma.** Let an arc of a tour go from the vertex `a` through the `k` midpoints `M` to
the vertex `b`, with distinct consecutive points, and let `D` be twice its length. Then
`D ≥ 2 k + 2`, or `D ≥ 2 k` and the vertices `a` and `b` are joined by a path of at most `k`
edges of `H_ρ`. -/
theorem arc_bound {a b : Fin m} {M : List (Point.{u} m ρ)} (hM : ∀ w ∈ M, w.asVertex = none)
    (h : (vertex a :: (M ++ [vertex b])).IsChain (· ≠ ·)) :
    2 * M.length + 2 ≤ pathD2 (vertex a) (M ++ [vertex b]) ∨
      (2 * M.length ≤ pathD2 (vertex a) (M ++ [vertex b]) ∧ cycDist m (ρ a) (ρ b) ≤ M.length) := by
  obtain ⟨h₁, h₂⟩ := path_bound h
  rw [hubSum_arc _ hM, List.getLastD_concat] at *
  simp only [hub_vertex, pos_vertex, cycDist_two_mul, List.length_append, List.length_singleton]
    at h₁ h₂
  by_cases hD : 2 * M.length + 2 ≤ pathD2 (vertex a) (M ++ [vertex b])
  · exact Or.inl hD
  · have := h₂ (by omega)
    exact Or.inr ⟨by omega, by omega⟩

/-- **Arc lemma, scaled.** For every natural number `s`, an arc from the vertex `a` through `k`
midpoints to the vertex `b`, with twice its length `D`, satisfies
`2 s (k + 1) ≤ s D + 2 k + 2 s [cycDist m (ρ a) (ρ b) ≤ s]`, that is,
`D / 2 + k / s + [cycDist m (ρ a) (ρ b) ≤ s] ≥ k + 1` if `s ≥ 1`. -/
theorem arc_bound_scaled (s : ℕ) {a b : Fin m} {M : List (Point.{u} m ρ)}
    (hM : ∀ w ∈ M, w.asVertex = none) (h : (vertex a :: (M ++ [vertex b])).IsChain (· ≠ ·)) :
    2 * s * (M.length + 1) ≤ s * pathD2 (vertex a) (M ++ [vertex b]) + 2 * M.length +
      2 * s * (if cycDist m (ρ a) (ρ b) ≤ s then 1 else 0) := by
  have e₁ : 2 * s * (M.length + 1) = s * (2 * M.length) + 2 * s := by ring
  rw [e₁]
  rcases arc_bound hM h with hD | ⟨hD, hc⟩
  · have := Nat.mul_le_mul_left s hD
    have e₂ : s * (2 * M.length + 2) = s * (2 * M.length) + 2 * s := by ring
    split_ifs <;> omega
  · have := Nat.mul_le_mul_left s hD
    split_ifs <;> omega

/-! ### Cutting a tour into arcs -/

/-- The points of a list of arcs: for every arc `(M, b)`, the midpoints `M` followed by the
vertex `b`. -/
def arcPoints (arcs : List (List (Point.{u} m ρ) × Fin m)) : List (Point.{u} m ρ) :=
  arcs.flatMap fun p => p.1 ++ [vertex p.2]

/-- Every list of points consists of arcs (midpoints, each list followed by a vertex), followed
by a list `E` of midpoints. -/
theorem exists_arcs (T : List (Point.{u} m ρ)) :
    ∃ (arcs : List (List (Point.{u} m ρ) × Fin m)) (E : List (Point.{u} m ρ)),
      T = arcPoints arcs ++ E ∧ (∀ p ∈ arcs, ∀ w ∈ p.1, w.asVertex = none) ∧
        ∀ w ∈ E, w.asVertex = none := by
  induction T with
  | nil => exact ⟨[], [], by simp [arcPoints], by simp, by simp⟩
  | cons x T ih =>
    obtain ⟨arcs, E, rfl, hM, hE⟩ := ih
    cases x with
    | vertex a =>
      refine ⟨([], a) :: arcs, E, by simp [arcPoints], ?_, hE⟩
      simpa using hM
    | mid i =>
      cases arcs with
      | nil => exact ⟨[], mid i :: E, by simp [arcPoints], by simp, by simpa using hE⟩
      | cons p arcs =>
        refine ⟨(mid i :: p.1, p.2) :: arcs, E, by simp [arcPoints], ?_, hE⟩
        simpa using hM

/-- The vertices of a list of arcs are the endpoints of the arcs, in order. -/
theorem filterMap_arcPoints {arcs : List (List (Point.{u} m ρ) × Fin m)}
    (hM : ∀ p ∈ arcs, ∀ w ∈ p.1, w.asVertex = none) :
    (arcPoints arcs).filterMap asVertex = arcs.map Prod.snd := by
  induction arcs with
  | nil => simp [arcPoints]
  | cons p arcs ih =>
    have h₁ : p.1.filterMap asVertex = [] :=
      List.filterMap_eq_nil_iff.2 (hM p List.mem_cons_self)
    have h₂ := ih fun q hq => hM q (List.mem_cons_of_mem _ hq)
    simp only [arcPoints, List.flatMap_cons, List.filterMap_append] at h₂ ⊢
    simp [h₁, h₂]

/-- Summing the scaled arc lemma along consecutive arcs, starting at the vertex `a`. Here
`(arcPoints arcs).length` is the number of points and `arcs.length` the number of vertices
visited, so their difference is the number of midpoints. -/
theorem arcs_bound (s : ℕ) (a : Fin m) (arcs : List (List (Point.{u} m ρ) × Fin m))
    (hM : ∀ p ∈ arcs, ∀ w ∈ p.1, w.asVertex = none)
    (h : (vertex a :: arcPoints arcs).IsChain (· ≠ ·)) :
    2 * s * (arcPoints arcs).length + 2 * arcs.length ≤
      s * pathD2 (vertex a) (arcPoints arcs) + 2 * (arcPoints arcs).length +
        2 * s * closePairs s ρ a (arcs.map Prod.snd) := by
  induction arcs generalizing a with
  | nil => simp [arcPoints, pathD2, closePairs]
  | cons p arcs ih =>
    obtain ⟨M, b⟩ := p
    have hM₁ : ∀ w ∈ M, w.asVertex = none := hM (M, b) List.mem_cons_self
    have hM₂ : ∀ q ∈ arcs, ∀ w ∈ q.1, w.asVertex = none :=
      fun q hq => hM q (List.mem_cons_of_mem _ hq)
    have hpts : arcPoints ((M, b) :: arcs) = M ++ vertex b :: arcPoints arcs := by
      simp [arcPoints]
    rw [hpts, List.isChain_cons_split] at h
    have h₁ := arc_bound_scaled s hM₁ h.1
    have h₂ := ih b hM₂ h.2
    rw [hpts, pathD2_split]
    simp only [List.length_append, List.length_cons, List.map_cons, closePairs] at h₁ h₂ ⊢
    nlinarith

/-- The vertices of the input, in the order of the input. -/
theorem filterMap_input : (input ρ).filterMap asVertex = List.finRange m := by
  simp [input, vertices, midpoints, List.filterMap_append, List.filterMap_map, Function.comp_def]

/-- **Tour bound.** Let `T` be a tour through the input, let `π` be the sequence of its vertices,
in the order of `T`, and let `s` be a natural number. Then twice the length of `T`, `D`, satisfies
`4 s m ≤ s D + 2 m + 2 s Y_ρ(π)`, that is, the length of `T` is at least
`2 m - m / s - Y_ρ(π)` if `s ≥ 1`. -/
theorem tour_bound (s : ℕ) (hm : 1 ≤ m) {T : List (Point.{u} m ρ)} (hT : T.Perm (input ρ)) :
    4 * s * m ≤ s * tourD2 T + 2 * m + 2 * s * cyclicClosePairs s ρ (T.filterMap asVertex) := by
  obtain ⟨arcs, E, rfl, hM, hE⟩ := exists_arcs T
  have hvert : (arcPoints arcs ++ E).filterMap asVertex = arcs.map Prod.snd := by
    rw [List.filterMap_append, filterMap_arcPoints hM, List.filterMap_eq_nil_iff.2 hE,
      List.append_nil]
  -- There is one arc for every vertex, and `2 m` points in total.
  have hcount : arcs.length = m := by
    have := (hT.filterMap asVertex).length_eq
    rwa [hvert, filterMap_input, List.length_map, List.length_finRange] at this
  have hlen : (arcPoints arcs).length + E.length = 2 * m := by
    have := hT.length_eq
    rwa [List.length_append, length_input] at this
  obtain ⟨⟨M₁, v₁⟩, arcs₁, rfl⟩ : ∃ p arcs₁, arcs = p :: arcs₁ :=
    List.exists_cons_of_ne_nil (by rintro rfl; simp at hcount; omega)
  -- Rotate the tour so that it starts with `E`, which then belongs to the first arc.
  set arcs' := (E ++ M₁, v₁) :: arcs₁
  have hrot : E ++ arcPoints ((M₁, v₁) :: arcs₁) = arcPoints arcs' := by
    simp [arcPoints, arcs']
  have hM' : ∀ p ∈ arcs', ∀ w ∈ p.1, w.asVertex = none := by
    intro p hp w hw
    rcases List.mem_cons.1 hp with rfl | hp
    · rcases List.mem_append.1 hw with hw | hw
      · exact hE w hw
      · exact hM _ List.mem_cons_self w hw
    · exact hM p (List.mem_cons_of_mem _ hp) w hw
  have hsnd : arcs'.map Prod.snd = ((M₁, v₁) :: arcs₁).map Prod.snd := rfl
  have hlen' : (arcPoints arcs').length = 2 * m := by
    rw [← hrot, List.length_append]
    omega
  -- The rotated tour ends at the last vertex `z`; read it as a closed path from `z`.
  obtain ⟨init, ⟨Mz, z⟩, hz⟩ : ∃ init last, arcs' = init ++ [last] := by
    rcases List.eq_nil_or_concat arcs' with h | ⟨init, last, h⟩
    · simp [arcs'] at h
    · exact ⟨init, last, by simpa using h⟩
  have hpts : arcPoints arcs' = (arcPoints init ++ Mz) ++ [vertex z] := by
    simp [hz, arcPoints]
  have htour : tourD2 (arcPoints ((M₁, v₁) :: arcs₁) ++ E) =
      pathD2 (vertex z) (arcPoints arcs') := by
    rw [tourD2_rotate, hrot, hpts, tourD2_concat]
  have hY : cyclicClosePairs s ρ (((M₁, v₁) :: arcs₁).map Prod.snd) =
      closePairs s ρ z (arcs'.map Prod.snd) := by
    rw [← hsnd, hz, List.map_append, cyclicClosePairs]
    simp
  have hchain : (vertex z :: arcPoints arcs').IsChain (· ≠ ·) := by
    have hnodup : (arcPoints arcs').Nodup := by
      rw [← hrot]
      exact List.perm_append_comm.nodup_iff.1 (hT.nodup_iff.2 nodup_input)
    rw [hpts] at hnodup ⊢
    refine isChain_ne_of_nodup ((List.perm_append_singleton _ _).nodup_iff.1 hnodup) ?_
    intro h
    rw [hpts, h] at hlen'
    simp at hlen'
    omega
  have key := arcs_bound s z arcs' hM' hchain
  have hcount' : arcs'.length = m := by simpa [arcs'] using hcount
  rw [hvert, hY, htour]
  rw [hlen', hcount'] at key
  nlinarith

end DeterministicInsertion.LowerBound
