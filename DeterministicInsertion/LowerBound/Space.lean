module

public import DeterministicInsertion.LowerBound.Cycle
public import DeterministicInsertion.Ledger

/-!
# The metric spaces of the lower bound

Fix `m` and a permutation `ρ` of `Fin m`, describing the Hamiltonian cycle `H_ρ` of the vertices
`Fin m` that visits the vertices at the positions `0, 1, …, m - 1` in this order (the vertex `a`
is at the position `ρ a`). The space `Point m ρ` has `2 m` points: the `m` vertices `vertex a`,
and the `m` midpoints `mid i` (written `w i` below) of the edges of `H_ρ`, where `w i`
subdivides the edge between the positions `i` and `i + 1` (mod `m`).

The metric is the shortest-path metric of the graph in which any two vertices are joined by an
edge of length `1`, and every midpoint `w i` is joined to the two endpoints of its edge of `H_ρ`
by edges of length `1/2`. A shortest path either follows the cycle obtained by subdividing `H_ρ`
(its `2 m` steps have length `1/2`), or it passes through a virtual *hub* at distance `1/2` from
every vertex and `1` from every midpoint. This graph is only a motivation; formally, the metric
is defined by the resulting formula. Every point `x` has a position `x.pos` on the subdivided
cycle `0, 1, …, 2 m - 1` (`2 ρ(a)` for the vertex `a`, and `2 i + 1` for `w i`) and a hub weight
`x.hub` (`1` for a vertex, `2` for a midpoint), and twice the distance is (`d2`, `dist_eq`)

  `d2 x y = min (cycDist (2 m) x.pos y.pos) (x.hub + y.hub)`.

We prove directly that this is a metric: the triangle inequality follows from the triangle
inequality of the cyclic distance and from `x.hub ≤ y.hub + cycDist (2 m) x.pos y.pos`
(`hub_le_hub_add_cycDist`), and distinct points have distinct positions (`pos_injective`).
Explicitly (`d2_vertex_vertex`, `d2_vertex_mid`, `d2_mid_mid`): distinct vertices are at
distance `1`; the vertex `a` and the midpoint `w i` are at distance `1/2` if `a` is an endpoint
of the edge `i` of `H_ρ`, and `3/2` otherwise; and distinct midpoints are at distance `1` if
their edges share an endpoint, and `2` otherwise. Hence all distances between distinct points
lie in `{1/2, 1, 3/2, 2}` (`dist_mem`). The key property of the metric is
that *short steps follow the cycle*: if `d2 x y < x.hub + y.hub`, then
`d2 x y = cycDist (2 m) x.pos y.pos` (`d2_eq_cycDist_of_lt`).

The input `input ρ` lists the vertices `0, …, m - 1` and then the midpoints `w 0, …, w (m - 1)`;
as a list of labels it is the same for every `ρ`. The tour `cycleTour ρ` visits the points in
the order of their positions on the subdivided cycle; all its `2 m` steps have length `1/2`, so
its length is `m` (`listCycleLength_cycleTour`), and every tour through the input is at least
this long, since its `2 m` steps join distinct points (`le_listCycleLength`).

Lengths are computed in natural numbers, as twice the actual lengths: `pathD2` and `tourD2`
correspond to `pathFrom` and `listCycleLength` (`pathFrom_eq`, `listCycleLength_eq`).
-/

@[expose] public section

open Equiv

namespace DeterministicInsertion.LowerBound

universe u

/-- The points of the instance built from the Hamiltonian cycle `H_ρ` of `Fin m`: the `m`
vertices and the `m` midpoints of the edges of `H_ρ`. The points do not depend on `ρ`; only the
metric does. -/
inductive Point (m : ℕ) (ρ : Perm (Fin m)) : Type u
  /-- The vertex `a`, at the position `ρ a` of `H_ρ`. -/
  | vertex (a : Fin m)
  /-- The midpoint `w i` of the edge of `H_ρ` between the positions `i` and `i + 1` (mod `m`). -/
  | mid (i : Fin m)
  deriving DecidableEq

variable {m : ℕ} {ρ : Perm (Fin m)}

namespace Point

/-- The position of a point on the cycle of length `2 m` obtained by subdividing every edge of
`H_ρ`: the vertex `a` is at `2 ρ(a)`, and the midpoint `w i` at `2 i + 1`. -/
def pos : Point.{u} m ρ → ℕ
  | vertex a => 2 * (ρ a : ℕ)
  | mid i => 2 * (i : ℕ) + 1

/-- The hub weight of a point: twice its distance to the virtual hub, that is, `1` for a vertex
and `2` for a midpoint. -/
def hub : Point.{u} m ρ → ℕ
  | vertex _ => 1
  | mid _ => 2

/-- The vertex label of a point: `some a` for the vertex `a`, and `none` for a midpoint. -/
def asVertex : Point.{u} m ρ → Option (Fin m)
  | vertex a => some a
  | mid _ => none

@[simp] theorem pos_vertex (a : Fin m) : (vertex a : Point.{u} m ρ).pos = 2 * (ρ a : ℕ) := rfl

@[simp] theorem pos_mid (i : Fin m) : (mid i : Point.{u} m ρ).pos = 2 * (i : ℕ) + 1 := rfl

@[simp] theorem hub_vertex (a : Fin m) : (vertex a : Point.{u} m ρ).hub = 1 := rfl

@[simp] theorem hub_mid (i : Fin m) : (mid i : Point.{u} m ρ).hub = 2 := rfl

@[simp] theorem asVertex_vertex (a : Fin m) : (vertex a : Point.{u} m ρ).asVertex = some a := rfl

@[simp] theorem asVertex_mid (i : Fin m) : (mid i : Point.{u} m ρ).asVertex = none := rfl

theorem pos_lt (x : Point.{u} m ρ) : x.pos < 2 * m := by
  cases x with
  | vertex a => have := (ρ a).isLt; simp only [pos_vertex]; omega
  | mid i => have := i.isLt; simp only [pos_mid]; omega

theorem pos_injective : Function.Injective (pos : Point.{u} m ρ → ℕ) := by
  intro x y h
  cases x <;> cases y <;> simp only [pos_vertex, pos_mid] at h
  · exact congrArg _ (ρ.injective (Fin.ext (by omega)))
  · omega
  · omega
  · exact congrArg _ (Fin.ext (by omega))

theorem one_le_hub (x : Point.{u} m ρ) : 1 ≤ x.hub := by cases x <;> simp

theorem hub_le_two (x : Point.{u} m ρ) : x.hub ≤ 2 := by cases x <;> simp

theorem hub_of_asVertex_eq_none {x : Point.{u} m ρ} (h : x.asVertex = none) : x.hub = 2 := by
  cases x <;> simp_all

end Point

open Point

/-- Twice the distance between two points: the smaller of the cyclic distance between their
positions on the subdivided cycle (a path along the cycle, whose steps have length `1/2`) and the
sum of their hub weights (a path through a virtual hub at distance `1/2` from every vertex and
`1` from every midpoint). Halved, this is the shortest-path metric of the graph in which any two
vertices are joined by an edge of length `1` and every midpoint `w i` is joined to the two
endpoints of its edge of `H_ρ` by edges of length `1/2`. -/
def d2 (x y : Point.{u} m ρ) : ℕ := min (cycDist (2 * m) x.pos y.pos) (x.hub + y.hub)

theorem d2_comm (x y : Point.{u} m ρ) : d2 x y = d2 y x := by
  rw [d2, d2, cycDist_comm, Nat.add_comm]

@[simp] theorem d2_self (x : Point.{u} m ρ) : d2 x x = 0 := by simp [d2]

theorem d2_le_cycDist (x y : Point.{u} m ρ) : d2 x y ≤ cycDist (2 * m) x.pos y.pos :=
  min_le_left _ _

theorem d2_le_hub (x y : Point.{u} m ρ) : d2 x y ≤ x.hub + y.hub := min_le_right _ _

theorem d2_le_four (x y : Point.{u} m ρ) : d2 x y ≤ 4 :=
  (d2_le_hub x y).trans (by have := hub_le_two x; have := hub_le_two y; omega)

theorem cycDist_pos_of_ne {x y : Point.{u} m ρ} (h : x ≠ y) : 0 < cycDist (2 * m) x.pos y.pos :=
  cycDist_pos (pos_lt x) (pos_lt y) fun h' => h (pos_injective h')

theorem d2_eq_zero {x y : Point.{u} m ρ} : d2 x y = 0 ↔ x = y := by
  refine ⟨fun h => ?_, fun h => h ▸ d2_self x⟩
  by_contra hxy
  have := cycDist_pos_of_ne hxy
  have := one_le_hub x
  unfold d2 at h
  omega

/-- Hub weights change by at most the cyclic distance: equal points have equal weights, and
distinct points are at cyclic distance at least `1`, while weights are `1` or `2`. -/
theorem hub_le_hub_add_cycDist (x y : Point.{u} m ρ) :
    x.hub ≤ y.hub + cycDist (2 * m) x.pos y.pos := by
  by_cases h : x = y
  · subst h; simp
  · have := cycDist_pos_of_ne h
    have := hub_le_two x
    have := one_le_hub y
    omega

theorem d2_triangle (x y z : Point.{u} m ρ) : d2 x z ≤ d2 x y + d2 y z := by
  have h₁ := cycDist_triangle (pos_lt x) (pos_lt y) (pos_lt z)
  have h₂ := hub_le_hub_add_cycDist x y
  have h₃ := hub_le_hub_add_cycDist z y
  rw [cycDist_comm] at h₃
  unfold d2
  omega

/-- The metric of the instance: `dist x y = d2 x y / 2`. -/
noncomputable instance : MetricSpace (Point.{u} m ρ) where
  dist x y := (d2 x y : ℝ) / 2
  dist_self x := by simp
  dist_comm x y := by rw [d2_comm]
  dist_triangle x y z := by
    have h : (d2 x z : ℝ) ≤ d2 x y + d2 y z := by exact_mod_cast d2_triangle x y z
    show (d2 x z : ℝ) / 2 ≤ (d2 x y : ℝ) / 2 + (d2 y z : ℝ) / 2
    linarith
  eq_of_dist_eq_zero {x y} h := by
    have h' : (d2 x y : ℝ) / 2 = 0 := h
    exact d2_eq_zero.1 (by exact_mod_cast (div_eq_zero_iff.1 h').resolve_right two_ne_zero)

theorem dist_eq (x y : Point.{u} m ρ) : dist x y = (d2 x y : ℝ) / 2 := rfl

/-! ### Distances -/

/-- A step between distinct points has `d2 x y ≥ x.hub + y.hub - 2`. This is clear for a step
through the hub; along the cycle, a vertex and a midpoint are at cyclic distance at least `1`,
and two distinct midpoints, at odd positions, at cyclic distance at least `2`. -/
theorem hub_add_hub_le {x y : Point.{u} m ρ} (h : x ≠ y) : x.hub + y.hub ≤ d2 x y + 2 := by
  have := cycDist_pos_of_ne h
  unfold d2
  cases x with
  | vertex a => cases y <;> simp only [hub_vertex, hub_mid] <;> omega
  | mid i =>
    cases y with
    | vertex b => simp only [hub_vertex, hub_mid]; omega
    | mid j =>
      have hij : (i : ℕ) ≠ j := fun h' => h (congrArg _ (Fin.ext h'))
      have := i.isLt
      have := j.isLt
      simp only [hub_mid, pos_mid] at *
      unfold cycDist
      omega

/-- **Short steps follow the cycle.** A step that is shorter than the path through the hub has
the length of the path along the subdivided cycle. -/
theorem d2_eq_cycDist_of_lt {x y : Point.{u} m ρ} (h : d2 x y < x.hub + y.hub) :
    d2 x y = cycDist (2 * m) x.pos y.pos := by
  unfold d2 at *
  omega

/-- Distinct vertices are at distance `1`: `d2 = 2`. -/
theorem d2_vertex_vertex {a b : Fin m} (h : a ≠ b) :
    d2 (vertex a : Point.{u} m ρ) (vertex b) = 2 := by
  have hab : (ρ a : ℕ) ≠ ρ b := fun h' => h (ρ.injective (Fin.ext h'))
  have := (ρ a).isLt
  have := (ρ b).isLt
  simp only [d2, pos_vertex, hub_vertex, cycDist]
  omega

/-- The vertex `a` and the midpoint `w i` are at distance `1/2` (`d2 = 1`) if `a` is an endpoint
of the edge `i` of `H_ρ`, that is, `ρ a = i` or `ρ a = i + 1 (mod m)`, and at distance `3/2`
(`d2 = 3`) otherwise. -/
theorem d2_vertex_mid (a i : Fin m) :
    d2 (vertex a : Point.{u} m ρ) (mid i) =
      if (ρ a : ℕ) = i ∨ (ρ a : ℕ) = (i + 1) % m then 1 else 3 := by
  have := (ρ a).isLt
  have := i.isLt
  have hmod : ((i : ℕ) + 1) % m = if (i : ℕ) + 1 = m then 0 else (i : ℕ) + 1 := by
    split_ifs with h
    · rw [h, Nat.mod_self]
    · exact Nat.mod_eq_of_lt (by omega)
  simp only [d2, pos_vertex, pos_mid, hub_vertex, hub_mid, cycDist, hmod]
  split_ifs <;> omega

/-- Distinct midpoints `w i` and `w j` are at distance `1` (`d2 = 2`) if their edges of `H_ρ`
share an endpoint, that is, `j = i + 1` or `i = j + 1 (mod m)`, and at distance `2` (`d2 = 4`)
otherwise. -/
theorem d2_mid_mid {i j : Fin m} (h : i ≠ j) :
    d2 (mid i : Point.{u} m ρ) (mid j) =
      if (j : ℕ) = (i + 1) % m ∨ (i : ℕ) = (j + 1) % m then 2 else 4 := by
  have hij : (i : ℕ) ≠ j := fun h' => h (Fin.ext h')
  have := i.isLt
  have := j.isLt
  have hmod (k : Fin m) : ((k : ℕ) + 1) % m = if (k : ℕ) + 1 = m then 0 else (k : ℕ) + 1 := by
    have := k.isLt
    split_ifs with h
    · rw [h, Nat.mod_self]
    · exact Nat.mod_eq_of_lt (by omega)
  simp only [d2, pos_mid, hub_mid, cycDist, hmod]
  split_ifs <;> omega

/-- All distances between distinct points lie in `{1/2, 1, 3/2, 2}`. -/
theorem dist_mem {x y : Point.{u} m ρ} (h : x ≠ y) :
    dist x y ∈ ({1 / 2, 1, 3 / 2, 2} : Set ℝ) := by
  have h₁ : d2 x y ≠ 0 := fun h' => h (d2_eq_zero.1 h')
  have h₂ := d2_le_four x y
  rw [dist_eq]
  obtain h | h | h | h : d2 x y = 1 ∨ d2 x y = 2 ∨ d2 x y = 3 ∨ d2 x y = 4 := by omega
  all_goals rw [h]; norm_num

/-! ### Lengths of paths and tours -/

/-- Twice the length of the path that starts at `a` and visits the points of `l` in order. -/
def pathD2 (a : Point.{u} m ρ) : List (Point.{u} m ρ) → ℕ
  | [] => 0
  | b :: l => d2 a b + pathD2 b l

/-- Twice the length of the closed tour that visits the points of `T` in order and returns to the
first one. -/
def tourD2 : List (Point.{u} m ρ) → ℕ
  | [] => 0
  | a :: l => pathD2 a (l ++ [a])

theorem pathFrom_eq (a : Point.{u} m ρ) (l : List (Point.{u} m ρ)) :
    pathFrom a l = (pathD2 a l : ℝ) / 2 := by
  induction l generalizing a with
  | nil => simp [pathFrom, pathD2]
  | cons b l ih =>
    simp only [pathFrom, pathD2, ih, dist_eq, Nat.cast_add]
    ring

theorem listCycleLength_eq (T : List (Point.{u} m ρ)) : listCycleLength T = (tourD2 T : ℝ) / 2 := by
  cases T with
  | nil => simp [listCycleLength, tourD2]
  | cons a l => exact pathFrom_eq a (l ++ [a])

theorem pathD2_split (a b : Point.{u} m ρ) (l r : List (Point.{u} m ρ)) :
    pathD2 a (l ++ b :: r) = pathD2 a (l ++ [b]) + pathD2 b r := by
  induction l generalizing a with
  | nil => simp [pathD2]
  | cons x l ih => simp only [List.cons_append, pathD2, ih, Nat.add_assoc]

/-- Tour lengths do not depend on the starting point. -/
theorem tourD2_rotate (l r : List (Point.{u} m ρ)) : tourD2 (l ++ r) = tourD2 (r ++ l) := by
  have h := listCycleLength_rotate l r
  rw [listCycleLength_eq, listCycleLength_eq] at h
  exact_mod_cast (by linarith : (tourD2 (l ++ r) : ℝ) = tourD2 (r ++ l))

/-- A tour that ends at `z` can be read as a closed path from `z`. -/
theorem tourD2_concat (G : List (Point.{u} m ρ)) (z : Point.{u} m ρ) :
    tourD2 (G ++ [z]) = pathD2 z (G ++ [z]) := by
  rw [tourD2_rotate]
  rfl

/-- Along a path whose consecutive points are distinct, every step has `d2 ≥ 1` (length at
least `1/2`), so `pathD2` is at least the number of steps. -/
theorem length_le_pathD2 {a : Point.{u} m ρ} {l : List (Point.{u} m ρ)}
    (h : (a :: l).IsChain (· ≠ ·)) : l.length ≤ pathD2 a l := by
  induction l generalizing a with
  | nil => simp
  | cons b l ih =>
    rw [List.isChain_cons_cons] at h
    have h₁ : d2 a b ≠ 0 := fun h' => h.1 (d2_eq_zero.1 h')
    have h₂ := ih h.2
    simp only [List.length_cons, pathD2]
    omega

/-- If every step of a path has `d2 ≤ 1`, then `pathD2` is at most the number of steps. -/
theorem pathD2_le_of_isChain {a : Point.{u} m ρ} {l : List (Point.{u} m ρ)}
    (h : (a :: l).IsChain fun x y => d2 x y ≤ 1) : pathD2 a l ≤ l.length := by
  induction l generalizing a with
  | nil => simp [pathD2]
  | cons b l ih =>
    rw [List.isChain_cons_cons] at h
    have := ih h.2
    simp only [List.length_cons, pathD2]
    omega

theorem pathD2_le (a : Point.{u} m ρ) (l : List (Point.{u} m ρ)) :
    pathD2 a l ≤ 4 * l.length := by
  induction l generalizing a with
  | nil => simp [pathD2]
  | cons b l ih =>
    have := ih b
    have := d2_le_four a b
    simp only [List.length_cons, pathD2]
    omega

/-- Every tour is at most twice as long as its number of points, as all distances are at most
`2`. -/
theorem listCycleLength_le (T : List (Point.{u} m ρ)) : listCycleLength T ≤ 2 * T.length := by
  rw [listCycleLength_eq]
  have : tourD2 T ≤ 4 * T.length := by
    cases T with
    | nil => simp [tourD2]
    | cons a l => simpa [tourD2] using pathD2_le a (l ++ [a])
  have h : (tourD2 T : ℝ) ≤ 4 * T.length := by exact_mod_cast this
  linarith

/-! ### The input and the optimal tour -/

/-- The vertices `0, 1, …, m - 1`, in this order. -/
def vertices (ρ : Perm (Fin m)) : List (Point.{u} m ρ) := (List.finRange m).map Point.vertex

/-- The midpoints `w 0, w 1, …, w (m - 1)`, in this order. -/
def midpoints (ρ : Perm (Fin m)) : List (Point.{u} m ρ) := (List.finRange m).map Point.mid

/-- The input: first the `m` vertices, then the `m` midpoints. As a list of labels, it does not
depend on `ρ`. -/
def input (ρ : Perm (Fin m)) : List (Point.{u} m ρ) := vertices ρ ++ midpoints ρ

theorem length_input : (input ρ).length = 2 * m := by
  simp [input, vertices, midpoints]
  omega

theorem mem_input (x : Point.{u} m ρ) : x ∈ input ρ := by
  cases x <;> simp [input, vertices, midpoints]

theorem nodup_input : (input ρ).Nodup := by
  rw [input, List.nodup_append]
  refine ⟨(List.nodup_finRange m).map fun _ _ h => Point.vertex.inj h,
    (List.nodup_finRange m).map fun _ _ h => Point.mid.inj h, ?_⟩
  simp [vertices, midpoints]

/-- The point at the position `k` of the subdivided cycle: the vertex at the position `k / 2` of
`H_ρ` if `k` is even, and the midpoint `w (k / 2)` if `k` is odd. -/
def ofPos (ρ : Perm (Fin m)) (k : Fin (2 * m)) : Point.{u} m ρ :=
  if (k : ℕ) % 2 = 0 then .vertex (ρ.symm ⟨k / 2, by have := k.isLt; omega⟩)
  else .mid ⟨k / 2, by have := k.isLt; omega⟩

theorem pos_ofPos (k : Fin (2 * m)) : (ofPos ρ k).pos = k := by
  unfold ofPos
  split_ifs with h
  · simp only [pos_vertex, apply_symm_apply]
    omega
  · simp only [pos_mid]
    omega

theorem ofPos_injective : Function.Injective (ofPos ρ) :=
  fun k k' h => Fin.ext (by rw [← pos_ofPos k, ← pos_ofPos k', h])

theorem ofPos_pos (x : Point.{u} m ρ) : ofPos ρ ⟨x.pos, pos_lt x⟩ = x :=
  pos_injective (pos_ofPos _)

/-- The tour along the subdivided cycle: the points at the positions `0, 1, …, 2 m - 1`, that is,
`vertex (ρ⁻¹ 0), w 0, vertex (ρ⁻¹ 1), w 1, …, vertex (ρ⁻¹ (m - 1)), w (m - 1)`. -/
def cycleTour (ρ : Perm (Fin m)) : List (Point.{u} m ρ) := List.ofFn (ofPos ρ)

theorem cycleTour_perm : (cycleTour ρ).Perm (input ρ) :=
  (List.perm_ext_iff_of_nodup (List.nodup_ofFn.2 ofPos_injective) nodup_input).2 fun x =>
    ⟨fun _ => mem_input x, fun _ => List.mem_ofFn.2 ⟨_, ofPos_pos x⟩⟩

/-- Every tour through the `2 m ≥ 2` points of the input has length at least `m`: its `2 m` steps
join distinct points. -/
theorem le_tourD2 (hm : 1 ≤ m) {T : List (Point.{u} m ρ)} (hT : T.Perm (input ρ)) :
    2 * m ≤ tourD2 T := by
  have hlen : T.length = 2 * m := hT.length_eq.trans length_input
  obtain ⟨a, l, rfl⟩ :=
    List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos (by omega : 0 < T.length))
  have hl : l ≠ [] := by
    rintro rfl
    simp at hlen
    omega
  have := length_le_pathD2 (isChain_ne_of_nodup (hT.nodup_iff.2 nodup_input) hl)
  simp only [List.length_append, List.length_cons, List.length_nil] at this hlen
  simp only [tourD2]
  omega

/-- Twice the length of the cycle tour is `2 m`: each of its `2 m` steps joins consecutive
positions of the subdivided cycle (including the last position `2 m - 1` and `0`), so it has
length at most `1/2`, and no tour through the input is shorter (`le_tourD2`). -/
theorem tourD2_cycleTour (hm : 1 ≤ m) : tourD2 (cycleTour ρ) = 2 * m := by
  refine le_antisymm ?_ (le_tourD2 hm cycleTour_perm)
  -- Consecutive positions are at cyclic distance `1`, including `2 m - 1` and `0`.
  have step (k k' : Fin (2 * m)) (h : (k' : ℕ) = k + 1 ∨ ((k : ℕ) + 1 = 2 * m ∧ (k' : ℕ) = 0)) :
      d2 (ofPos ρ k) (ofPos ρ k') ≤ 1 := by
    refine (d2_le_cycDist _ _).trans ?_
    rw [pos_ofPos, pos_ofPos]
    have := k.isLt
    unfold cycDist
    omega
  unfold cycleTour
  have hlen : (List.ofFn (ofPos ρ)).length = 2 * m := List.length_ofFn
  have hne : List.ofFn (ofPos ρ) ≠ [] := List.ne_nil_of_length_pos (by omega)
  obtain ⟨a, l, hal⟩ := List.exists_cons_of_ne_nil hne
  have ha : a = ofPos ρ ⟨0, by omega⟩ := by
    have : (List.ofFn (ofPos ρ))[0]'(by omega) = ofPos ρ ⟨0, by omega⟩ := List.getElem_ofFn _
    simpa [hal] using this
  have hchain : (List.ofFn (ofPos ρ) ++ [a]).IsChain fun x y => d2 x y ≤ 1 := by
    rw [List.isChain_append]
    refine ⟨List.isChain_iff_getElem.2 fun i hi => ?_, List.isChain_singleton _, ?_⟩
    · simp only [List.getElem_ofFn]
      exact step _ _ (Or.inl rfl)
    · intro x hx y hy
      rw [List.getLast?_eq_some_getLast hne, Option.mem_some_iff, List.getLast_ofFn] at hx
      simp only [List.head?_cons, Option.mem_some_iff] at hy
      subst hx hy
      rw [ha]
      exact step _ _ (Or.inr ⟨by simp; omega, rfl⟩)
  rw [hal, List.cons_append] at hchain
  have := pathD2_le_of_isChain hchain
  rw [hal, tourD2]
  rw [hal, List.length_cons] at hlen
  simp only [List.length_append, List.length_cons, List.length_nil] at this
  omega

/-- **The optimum.** The cycle tour has length `m`. -/
theorem listCycleLength_cycleTour (hm : 1 ≤ m) : listCycleLength (cycleTour ρ) = m := by
  rw [listCycleLength_eq, tourD2_cycleTour hm]
  push_cast
  ring

/-- **The optimum.** Every tour through the input has length at least `m`. -/
theorem le_listCycleLength (hm : 1 ≤ m) {T : List (Point.{u} m ρ)} (hT : T.Perm (input ρ)) :
    (m : ℝ) ≤ listCycleLength T := by
  rw [listCycleLength_eq]
  have h : ((2 * m : ℕ) : ℝ) ≤ tourD2 T := by exact_mod_cast le_tourD2 hm hT
  push_cast at h
  linarith

end DeterministicInsertion.LowerBound
