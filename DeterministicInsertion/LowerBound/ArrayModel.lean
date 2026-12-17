module

public import DeterministicInsertion.LowerBound.Result

/-!
# Array algorithms are insertion algorithms

In the *array model* of online metric TSP (`OnlineTSP.exists_competitive_online_array` in
`Challenge.lean`), the number `n` of requests, the *horizon*, is known in advance, and every
request is written, upon arrival, irrevocably into an empty cell of an array; the requests in the
occupied cells, read from left to right, form the current path. We model a deterministic algorithm
in this model, with any number of cells, by `IsArrayAlgorithm`: a function `A` that maps the
horizon `n` and the requests `xs` received so far to the contents `A n xs` of the array, a list of
pairs `(cell, request)` in increasing order of the cells, with one write per arrival and using
only distances.

This file formalizes the first sentence of the remarks after the proof of Theorem `thm:lower`:
*every algorithm in the array model is in particular an insertion algorithm*.

* **One write is one insertion** (`exists_eq_insert_of_perm`). If a request `x` is written into an
  empty cell `c`, the requests in the cells before `c` stay before `x`, and those in the cells
  after `c` stay after `x`: reading the array from left to right, `x` is inserted at one position.
* **The insertion algorithm** (`arrayTour`, `IsArrayAlgorithm.isOnlineAlgorithm`). For every
  horizon `n ≥ 1`, reading the array from left to right is a deterministic online algorithm in the
  sense of `IsOnlineAlgorithm`, on the first `n` requests (`arrayTour_of_length_le`); later
  requests, which the array algorithm does not handle, are appended at the end.
-/

@[expose] public section

namespace DeterministicInsertion.LowerBound

universe u

/-- A *deterministic online algorithm in the array model*, with any number of cells: a function
`A` that maps the horizon `n` and the list `xs` of the requests received so far, in order of
arrival, to the contents `A n xs` of the array, a list of pairs `(c, x)`, each meaning that the
cell `c` holds the request `x`. It is defined uniformly for all metric spaces in the universe
`u`, and it has the properties 1–3 of `OnlineTSP.exists_competitive_online_array`, without a
bound on the cells:

1. *One irrevocable write per arrival* (`write`): while fewer than `n` requests have arrived, the
   arrival of `x` adds one pair `(c, x)` for a cell `c` that was empty, and keeps the other pairs.
2. *Every request is stored once* (`ordered`, `perm`): for `n ≥ 1` and at most `n` requests, the
   pairs are listed in strictly increasing order of their cells, and the requests stored in the
   array are exactly the requests received.
3. *Only distances are used* (`only_distances`): relabeling the requests by a map that preserves
   the distances between them keeps every request in the same cell.

The cost after the arrival of `xs` is read off the requests `(A n xs).map Prod.snd`, from left to
right: the length of the path through them, or of the tour that returns from the last occupied
cell to the first. An algorithm that uses only the cells `0, …, N - 1`, such as the algorithm of
`OnlineTSP.exists_competitive_online_array`, is in particular such an algorithm. -/
structure IsArrayAlgorithm (A : ∀ {β : Type u} [MetricSpace β], ℕ → List β → List (ℕ × β)) :
    Prop where
  write : ∀ {β : Type u} [MetricSpace β] (n : ℕ) (xs : List β) (x : β), xs.length < n →
    ∃ c : ℕ, c ∉ (A n xs).map Prod.fst ∧ (A n (xs ++ [x])).Perm ((c, x) :: A n xs)
  ordered : ∀ {β : Type u} [MetricSpace β] (n : ℕ) (xs : List β), 0 < n → xs.length ≤ n →
    (A n xs).Pairwise fun a b => a.1 < b.1
  perm : ∀ {β : Type u} [MetricSpace β] (n : ℕ) (xs : List β), 0 < n → xs.length ≤ n →
    ((A n xs).map Prod.snd).Perm xs
  only_distances : ∀ {β γ : Type u} [MetricSpace β] [MetricSpace γ] (f : β → γ) (n : ℕ)
    (xs : List β), (∀ a ∈ xs, ∀ b ∈ xs, dist (f a) (f b) = dist a b) →
      A n (xs.map f) = (A n xs).map fun a => (a.1, f a.2)

/-- **One write is one insertion.** Let `L` and `L'` be lists of pairs `(cell, request)` in
strictly increasing order of their cells, and let `L'` be a permutation of `(c, x) :: L`, for a
cell `c` that is empty in `L`. Then `L'` is obtained from `L` by inserting `(c, x)` at one
position: `L = l ++ r` and `L' = l ++ (c, x) :: r`, where `l` consists of the pairs in the cells
before `c` and `r` of those in the cells after `c`. Indeed, `l ++ (c, x) :: r` is again in
increasing order of the cells, and two lists in strictly increasing order of the cells that are
permutations of each other are equal. -/
theorem exists_eq_insert_of_perm {α : Type*} {L L' : List (ℕ × α)} {c : ℕ} {x : α}
    (hL : L.Pairwise fun a b => a.1 < b.1) (hL' : L'.Pairwise fun a b => a.1 < b.1)
    (hc : c ∉ L.map Prod.fst) (h : L'.Perm ((c, x) :: L)) :
    ∃ l r, L = l ++ r ∧ L' = l ++ (c, x) :: r := by
  let p : ℕ × α → Bool := fun a => decide (a.1 < c)
  -- The pairs before the first cell after `c` are in cells before `c`, the others after `c`.
  have hsplit : ∀ L : List (ℕ × α), (L.Pairwise fun a b => a.1 < b.1) → c ∉ L.map Prod.fst →
      (∀ a ∈ L.takeWhile p, a.1 < c) ∧ ∀ b ∈ L.dropWhile p, c < b.1 := by
    intro L hL hc
    induction L with
    | nil => simp
    | cons a L ih =>
      rw [List.pairwise_cons] at hL
      simp only [List.map_cons, List.mem_cons, not_or] at hc
      by_cases ha : a.1 < c
      · have hpa : p a = true := by simpa [p] using ha
        rw [List.takeWhile_cons_of_pos hpa, List.dropWhile_cons_of_pos hpa]
        obtain ⟨ih₁, ih₂⟩ := ih hL.2 hc.2
        refine ⟨fun b hb => ?_, ih₂⟩
        rcases List.mem_cons.1 hb with rfl | hb
        · exact ha
        · exact ih₁ b hb
      · have hpa : ¬p a = true := by simpa [p] using ha
        rw [List.takeWhile_cons_of_neg hpa, List.dropWhile_cons_of_neg hpa]
        refine ⟨by simp, fun b hb => ?_⟩
        rcases List.mem_cons.1 hb with rfl | hb
        · exact lt_of_le_of_ne (not_lt.1 ha) hc.1
        · exact (not_lt.1 ha).trans_lt (hL.1 b hb)
  obtain ⟨hl, hr⟩ := hsplit L hL hc
  have hLlr : L = L.takeWhile p ++ L.dropWhile p := List.takeWhile_append_dropWhile.symm
  refine ⟨L.takeWhile p, L.dropWhile p, hLlr, ?_⟩
  have hs : (L.takeWhile p ++ (c, x) :: L.dropWhile p).Pairwise fun a b => a.1 < b.1 := by
    rw [hLlr, List.pairwise_append] at hL
    rw [List.pairwise_append, List.pairwise_cons]
    refine ⟨hL.1, ⟨hr, hL.2.1⟩, fun a ha b hb => ?_⟩
    rcases List.mem_cons.1 hb with rfl | hb
    · exact hl a ha
    · exact hL.2.2 a ha b hb
  refine List.Perm.eq_of_pairwise (fun a b _ _ h₁ h₂ => absurd (h₁.trans h₂) (lt_irrefl _))
    hL' hs ?_
  rw [hLlr] at h
  exact h.trans List.perm_middle.symm

/-- The insertion algorithm of an array algorithm `A` with horizon `n`: its tour of the requests
`xs` consists of the requests in the array of `A` after the arrival of the first `n` requests,
read from left to right, followed by the later requests in order of arrival. On the first `n`
requests, it is the order of the array (`arrayTour_of_length_le`). -/
def arrayTour (A : ∀ {β : Type u} [MetricSpace β], ℕ → List β → List (ℕ × β)) (n : ℕ)
    {β : Type u} [MetricSpace β] (xs : List β) : List β :=
  (A n (xs.take n)).map Prod.snd ++ xs.drop n

variable {A : ∀ {β : Type u} [MetricSpace β], ℕ → List β → List (ℕ × β)}

theorem arrayTour_of_length_le {n : ℕ} {β : Type u} [MetricSpace β] {xs : List β}
    (h : xs.length ≤ n) : arrayTour A n xs = (A n xs).map Prod.snd := by
  rw [arrayTour, List.take_of_length_le h, List.drop_of_length_le h, List.append_nil]

/-- **Every array algorithm is an insertion algorithm.** For every horizon `n ≥ 1`, reading the
array of `A` from left to right (`arrayTour A n`) is a deterministic online algorithm in the sense
of `IsOnlineAlgorithm`. While fewer than `n` requests have arrived, every arrival is one write into
an empty cell, which is an insertion (`exists_eq_insert_of_perm`); later requests are appended at
the end. -/
theorem IsArrayAlgorithm.isOnlineAlgorithm (hA : IsArrayAlgorithm A) {n : ℕ} (hn : 0 < n) :
    IsOnlineAlgorithm (arrayTour A n) where
  legal {β} _ xs x := by
    by_cases hxs : xs.length < n
    · have hxs' : (xs ++ [x]).length ≤ n := by simpa using hxs
      obtain ⟨c, hc, hperm⟩ := hA.write n xs x hxs
      obtain ⟨l, r, h₁, h₂⟩ := exists_eq_insert_of_perm (hA.ordered n xs hn hxs.le)
        (hA.ordered n (xs ++ [x]) hn hxs') hc hperm
      refine ⟨l.map Prod.snd, r.map Prod.snd, ?_, ?_⟩
      · rw [arrayTour_of_length_le hxs.le, h₁, List.map_append]
      · rw [arrayTour_of_length_le hxs', h₂, List.map_append, List.map_cons]
    · have hxs' : n ≤ xs.length := not_lt.1 hxs
      refine ⟨arrayTour A n xs, [], (List.append_nil _).symm, ?_⟩
      simp only [arrayTour, List.take_append_of_le_length hxs', List.drop_append_of_le_length hxs',
        List.append_assoc]
  perm {β} _ xs :=
    ((hA.perm n (xs.take n) hn (List.length_take_le _ _)).append_right _).trans
      (by rw [List.take_append_drop])
  only_distances {β γ} _ _ f xs hf := by
    have hf' : ∀ a ∈ xs.take n, ∀ b ∈ xs.take n, dist (f a) (f b) = dist a b :=
      fun a ha b hb => hf a (List.mem_of_mem_take ha) b (List.mem_of_mem_take hb)
    simp only [arrayTour, ← List.map_take, ← List.map_drop, hA.only_distances f n _ hf',
      List.map_map, List.map_append]
    rfl

end DeterministicInsertion.LowerBound
