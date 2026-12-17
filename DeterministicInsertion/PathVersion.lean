module

public import DeterministicInsertion.AdaptiveBinary
public import DeterministicInsertion.Equivariance
public import DeterministicInsertion.Extensions.Pieces

/-!
# The path version of the main theorem

The remarks after `thm:main` state that the theorem also holds for the *path* version of online
metric TSP, in which the tour does not return to its starting point: the algorithm maintains a
path through the requests that changes only by insertions (into a gap between two consecutive
points, or at either end), and its length is compared with the length `OPT_p` of a shortest
path through the requests.

The path of the algorithm is its tour `onlineTour xs` without the edge that returns to the first
request. As a list, it is `onlineTour xs` itself, read from its first point to its last point,
and its length is `Extension.linearLength (onlineTour xs)`, the length of the path read from an
array in the array model (`OnlineTSP.linearLength` in `Challenge`).

1. `Runs.root_head`: the root entry, which holds the first request, is the first entry of the
   state. The entries are sorted by their keys (`Runs.ordered`), and the key of the root is
   smaller than every other key: the root has no parent, so its children are on its right side
   (`Entry.child`), and every other address begins with a right branch token
   (`Runs.root_or_right`), which is larger than the terminal token of the root.
2. `onlineTour_cons`: the tour of the requests `x :: xs` begins with `x`. Thus the edge that
   closes the tour returns to the first request (`listCycleLength_eq_linearLength_add`), and
   deleting it leaves the path `onlineTour xs`.
3. The path changes only by legal insertions, since the tour does (`onlineTour_legal`); this is
   the same statement about lists. As the first request stays first, the new request is never
   inserted before it, and an insertion into the gap that closes the tour is an insertion at the
   end of the path.
4. `onlineTour_path_competitive`: the path is not longer than the tour
   (`Extension.linearLength_le_cycle`), so its length is at most `C * OPT(x_1, …, x_t)`, with
   `C = competitiveConstant`.
5. `onlineTour_path_competitive_path`: closing a path into a tour at most doubles its length
   (`Extension.cycle_le_twice_linearLength`, by the triangle inequality), so the path is
   `2C`-competitive against every path through the requests, in particular a shortest one.

`deterministic_online_metric_tsp_path` collects these facts, together with the exact rational
implementation and its polynomial bit cost, which are those of `deterministic_online_metric_tsp`:
the path is the list of the tour, so the implementation `adaptiveBinaryTour` computes it.
-/

@[expose] public section

namespace DeterministicInsertion

open Extension

variable {α : Type*} [MetricSpace α]

/-- Every entry of the state other than the root has an address that begins with a right branch
token. The root has no parent, so its children are placed on its right (`Entry.child`); every
other new entry extends the address of its center. -/
theorem Runs.root_or_right {xs : List α} {s : State α} (h : Runs xs s) {p : Entry α}
    (hp : p ∈ s.entries) :
    p = Entry.root s.first ∨ ∃ k i rest, p.address = branchToken true k i :: rest := by
  induction h generalizing p with
  | first x => exact Or.inl (List.mem_singleton.mp hp)
  | @next xs s x hs hx ih =>
    rcases (State.mem_insert hx).mp hp with rfl | hp
    · right
      rcases ih (s.select_spec x hx).1 with he | ⟨k, i, rest, he⟩
      · refine ⟨(s.select x hx).level - 1, s.entries.length, [], ?_⟩
        simp [State.newEntry, Entry.child, he, Entry.root, branchKey]
      · refine ⟨k, i, rest ++ branchKey (s.newEntry x hx).right ((s.select x hx).level - 1)
          s.entries.length, ?_⟩
        simp [State.newEntry, Entry.child, he]
    · exact ih hp

/-- **The first request comes first.** The root entry, which holds the first request, is the
first entry of the state: the entries are sorted by their keys (`Runs.ordered`), and the key
`[terminalToken]` of the root is smaller than the key of every other entry, which begins with a
right branch token (`Runs.root_or_right`). -/
theorem Runs.root_head {xs : List α} {s : State α} (h : Runs xs s) :
    ∃ rest, s.entries = Entry.root s.first :: rest := by
  obtain ⟨q, rest, hq⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem s.root_mem)
  refine ⟨rest, ?_⟩
  rw [hq]
  congr 1
  by_contra hne
  have hroot : Entry.root s.first ∈ rest := by
    have h' := s.root_mem
    rw [hq] at h'
    exact (List.mem_cons.mp h').resolve_left (Ne.symm hne)
  have hord := h.ordered
  rw [hq] at hord
  have hb : q.before (Entry.root s.first) := (List.pairwise_cons.mp hord).1 _ hroot
  rcases h.root_or_right (hq ▸ List.mem_cons_self) with he | ⟨k, i, r, he⟩
  · exact hne he
  · have hlt : (Entry.root s.first).key < q.key := by
      simp only [Entry.key, Entry.root, he, List.nil_append, List.cons_append]
      exact List.Lex.rel (by simp [branchToken, terminalToken, orderToken_lt])
    exact lt_asymm hlt hb

/-- Deleting the edge that closes a tour: the tour `a :: l` is the path `a :: l` together with
the edge from its last point `l.getLastD a` back to its first point `a`. -/
theorem listCycleLength_eq_linearLength_add (a : α) (l : List α) :
    listCycleLength (a :: l) = linearLength (a :: l) + dist (l.getLastD a) a := by
  change pathFrom a (l ++ [a]) = pathFrom a l + _
  rw [pathFrom_append_last]
  simp [pathFrom]

variable [DecidableEq α]

omit [DecidableEq α] in
/-- The first point of the state is the first request. -/
theorem RunsWithCopies.head_first {xs ds : List α} {s : State α} (h : RunsWithCopies xs ds s) :
    xs.head? = some s.first := by
  induction h with
  | first p => rfl
  | duplicate h _ ih => rw [List.head?_append, ih]; rfl
  | fresh h hp ih => rw [List.head?_append, ih]; rfl

/-- **The tour of the algorithm begins with the first request** `x`, after every arrival
(`Runs.root_head`; a repeated request `x` is written next to the first copy of `x`). -/
theorem onlineTour_cons (x : α) (xs : List α) : ∃ r, onlineTour (x :: xs) = x :: r := by
  obtain ⟨ds, s, hs⟩ := RunsWithCopies.exists (List.cons_ne_nil x xs)
  have hfirst : s.first = x := by
    have h := hs.head_first
    simp only [List.head?_cons, Option.some.injEq] at h
    exact h.symm
  obtain ⟨rest, he⟩ := hs.distinct.root_head
  obtain ⟨n, hn⟩ : ∃ n, (x :: xs).count x = n + 1 := ⟨xs.count x, List.count_cons_self⟩
  rw [hs.tour, State.tour, he, List.map_cons, expand_cons]
  change ∃ r, List.replicate ((x :: xs).count s.first) s.first ++ _ = _
  rw [hfirst, hn, List.replicate_succ, List.cons_append]
  exact ⟨_, rfl⟩

/-- The path of the algorithm is at most as long as its tour, so at most `C` times as long as
every tour through the requests. -/
theorem onlineTour_path_competitive {xs t : List α} (ht : t.Perm xs) :
    linearLength (onlineTour xs) ≤ competitiveConstant * listCycleLength t :=
  (linearLength_le_cycle _).trans (onlineTour_competitive ht)

/-- **The path of the algorithm is `2C`-competitive** against every path through the requests:
closing that path into a tour at most doubles its length. -/
theorem onlineTour_path_competitive_path {xs t : List α} (ht : t.Perm xs) :
    linearLength (onlineTour xs) ≤ 2 * competitiveConstant * linearLength t := by
  have h₁ := onlineTour_path_competitive ht
  have h₂ := mul_le_mul_of_nonneg_left (cycle_le_twice_linearLength t) competitiveConstant_pos.le
  linarith

theorem competitiveConstant_lt_five : competitiveConstant < 5 * 10 ^ 24 := by
  norm_num [competitiveConstant, sourceConstant, exceptionalConstant, ε]

/-- **The path version of the main theorem** (remarks after `thm:main`). There is a constant
`C < 5 * 10 ^ 24` (`competitiveConstant`) and, for every metric space with decidable equality,
a deterministic online algorithm `A` (`onlineTour`), whose output `A xs` after the arrivals `xs`
is read as a path from its first to its last point, with the following properties.
1. The path starts at the first request `x`, and it is the tour of the algorithm without the
   edge from the last point back to `x`.
2. Legal insertions: the new request is inserted into the old path (between two consecutive
   points, or at an end).
3. Every request is visited, with its repetitions.
4. The path is at most `C` times as long as every tour through the requests.
5. The path is at most `2C` times as long as every path through the requests.
6. The exact rational implementation `adaptiveBinaryTour` of `deterministic_online_metric_tsp`
   computes the path.
7. Its work after the arrivals `xs` (`adaptivePrefixWork`) is polynomial: at most
   `xs.length * updatePolynomial xs.length B` bit operations if all distances between requests
   have numerators and denominators of at most `B` bits. -/
theorem deterministic_online_metric_tsp_path :
    ∃ C : ℝ, 0 < C ∧ C < 5 * 10 ^ 24 ∧ ∀ (β : Type*) [MetricSpace β] [DecidableEq β],
      ∃ A : List β → List β,
        (∀ x xs, ∃ r, A (x :: xs) = x :: r ∧
          listCycleLength (A (x :: xs)) = linearLength (A (x :: xs)) + dist (r.getLastD x) x) ∧
        (∀ xs x, ∃ l r, A xs = l ++ r ∧ A (xs ++ [x]) = l ++ x :: r) ∧
        (∀ xs, List.Perm (A xs) xs) ∧
        (∀ xs t, List.Perm t xs → linearLength (A xs) ≤ C * listCycleLength t) ∧
        (∀ xs t, List.Perm t xs → linearLength (A xs) ≤ 2 * C * linearLength t) ∧
        (∀ (d : β → β → BinaryDistance) xs,
          (∀ a b, ((d a b).value : ℝ) = dist a b) → (∀ a b, 0 < (d a b).den) →
          adaptiveBinaryTour d xs = some (A xs)) ∧
        (∀ (d : β → β → BinaryDistance) xs B, (∀ a ∈ xs, ∀ b ∈ xs, (d a b).width ≤ B) →
          adaptivePrefixWork d xs ≤ xs.length * updatePolynomial xs.length B) := by
  refine ⟨competitiveConstant, competitiveConstant_pos, competitiveConstant_lt_five, fun β _ _ => ?_⟩
  refine ⟨onlineTour, fun x xs => ?_, onlineTour_legal, onlineTour_perm,
    fun _ _ ht => onlineTour_path_competitive ht, fun _ _ ht => onlineTour_path_competitive_path ht,
    adaptiveBinaryTour_eq, adaptive_prefix_work_polynomial⟩
  obtain ⟨r, hr⟩ := onlineTour_cons x xs
  exact ⟨r, hr, by rw [hr, listCycleLength_eq_linearLength_add]⟩

end DeterministicInsertion
