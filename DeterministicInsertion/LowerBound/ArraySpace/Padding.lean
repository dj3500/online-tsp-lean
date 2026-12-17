module

public import DeterministicInsertion.LowerBound.ArraySpace.Result

/-!
# Inputs of exactly `n` distinct requests

This file proves the final form of the space lower bound in the array model,
`DeterministicInsertion.LowerBound.randomized_array_space_lower_bound`: the bad input consists of
exactly `n` distinct requests, all in `[0, 1]`, and the algorithm is compared with the optimum on
the final array, after all `n` requests. It also proves
`DeterministicInsertion.LowerBound.randomized_array_space_lower_bound_known_optimum`: when every
prefix of the input is compared with its own optimum, the lower bound holds even if the algorithm
knows in advance that the input consists of `n` distinct requests in `[0, 1]` among which are `0`
and `1`, so that the optimum of the whole input is `1`.

Both theorems pad the input `xs₀` of `randomized_array_space_lower_bound_prefix`, which consists
of at most `n - 2` distinct requests in `(0, 1)`, with distinct new requests (`exists_padding`).

* *The final array.* The input `xs₀` has at least two requests, since otherwise every path through
  them would have length `0` (`spaceLinearLength_eq_zero`). We pad `xs₀` with new requests strictly
  between its smallest request `lo` and its largest request `hi`. Visiting the padded input in
  increasing order costs at most `hi - lo` (`spacePathLength_le_of_sorted`), which is at most the
  length of every ordering of `xs₀` (`dist_le_spaceLinearLength`). On the other hand, the path
  read from the array only gets longer when further requests arrive
  (`spaceLinearLength_le_append`): the old entries of the array form a sublist of the new array
  (`filter_eq_of_perm`), and by the triangle inequality the path through a sublist is not longer
  (`gapLen_le_gapSum`, `gapSum_filter_le`). So the inequality for `xs₀` carries over to the padded
  input.
* *Known optimum.* The input is `xs₀`, followed by `0` and `1`, followed by distinct new requests
  in `(0, 1)`; its prefix `xs₀` is the bad prefix.
-/

@[expose] public section

open MeasureTheory

namespace DeterministicInsertion.LowerBound

/-! ### Lengths of paths -/

section Paths

variable {β : Type*} [PseudoMetricSpace β]

/-- Lengths of paths are nonnegative. -/
theorem spacePathLength_nonneg : ∀ (a : β) (l : List β), 0 ≤ spacePathLength a l
  | _, [] => le_rfl
  | _, b :: l => add_nonneg dist_nonneg (spacePathLength_nonneg b l)

/-- Lengths of paths are nonnegative. -/
theorem spaceLinearLength_nonneg : ∀ l : List β, 0 ≤ spaceLinearLength l
  | [] => le_rfl
  | a :: l => spacePathLength_nonneg a l

/-- A list with at most one point is a path of length `0`. -/
theorem spaceLinearLength_eq_zero : ∀ {l : List β}, l.length ≤ 1 → spaceLinearLength l = 0
  | [], _ => rfl
  | [_], _ => rfl
  | _ :: _ :: _, h => by simp at h

/-- A path that starts at `a` is at least as long as the distance from `a` to each of its
points. -/
theorem dist_le_spacePathLength :
    ∀ (a : β) (l : List β), ∀ y ∈ l, dist a y ≤ spacePathLength a l
  | _, [], _, hy => absurd hy List.not_mem_nil
  | a, b :: l, y, hy => by
    simp only [spacePathLength]
    rcases List.mem_cons.1 hy with hyb | hy
    · rw [hyb]
      linarith [spacePathLength_nonneg b l]
    · linarith [dist_triangle a b y, dist_le_spacePathLength b l y hy]

/-- A path is at least as long as the distance between any two of its points. -/
theorem dist_le_spaceLinearLength :
    ∀ (l : List β), ∀ x ∈ l, ∀ y ∈ l, dist x y ≤ spaceLinearLength l
  | [], _, hx, _, _ => absurd hx List.not_mem_nil
  | a :: l, x, hx, y, hy => by
    simp only [spaceLinearLength]
    rcases List.mem_cons.1 hx with hxa | hx <;> rcases List.mem_cons.1 hy with hya | hy
    · rw [hxa, hya, dist_self]
      exact spacePathLength_nonneg a l
    · rw [hxa]
      exact dist_le_spacePathLength a l y hy
    · rw [hya, dist_comm]
      exact dist_le_spacePathLength a l x hx
    · have h₁ := dist_le_spaceLinearLength l x hx y hy
      have h₂ : spaceLinearLength l ≤ spacePathLength a l := by
        cases l with
        | nil => exact absurd hx List.not_mem_nil
        | cons b l =>
          simp only [spaceLinearLength, spacePathLength]
          linarith [dist_nonneg (x := a) (y := b)]
      linarith

end Paths

namespace ArraySpace

/-! ### The path read from the array only gets longer -/

/-- **The triangle inequality along a block.** The gap `(a, b)` is at most as long as the gaps of
the block `a, m, b` together. -/
theorem gapLen_le_gapSum : ∀ (a b : ℕ × ℝ) (m : List (ℕ × ℝ)),
    gapLen a b ≤ gapSum gapLen (a :: (m ++ [b]))
  | a, b, [] => by simp
  | a, b, v :: m => by
    simp only [List.cons_append, gapSum_cons_cons]
    have ih := gapLen_le_gapSum v b m
    have tri : gapLen a b ≤ gapLen a v + gapLen v b := abs_sub_le _ _ _
    linarith

/-- **The path read from the array only gets longer.** For a deterministic algorithm in the array
model, the path read from the array after the further requests `Y` is at least as long as the
path read from it before them: the old entries form a sublist of the new array
(`filter_eq_of_perm`), and by the triangle inequality the path through a sublist is not longer
(`gapSum_filter_le`). -/
theorem spaceLinearLength_le_append {n : ℕ} {M : ℝ} {A : List ℝ → List (ℕ × ℝ)}
    (hW : WritesOnce n A) (hF : FitsArray n M A) {X Y : List ℝ}
    (hXY : X.length + Y.length ≤ n) :
    spaceLinearLength ((A X).map Prod.snd) ≤ spaceLinearLength ((A (X ++ Y)).map Prod.snd) := by
  rw [spaceLinearLength_map_snd, spaceLinearLength_map_snd]
  obtain ⟨Z, hZ, -, hZc⟩ := hW.exists_perm_append X Y hXY
  obtain ⟨hL, -, -⟩ := hF (X ++ Y) (by rw [List.length_append]; exact hXY)
  obtain ⟨hL₀, -, -⟩ := hF X (by omega)
  set old : ℕ × ℝ → Bool := fun e => decide (e.1 ∈ (A X).map Prod.fst)
  have hfilter : (A (X ++ Y)).filter old = A X :=
    filter_eq_of_perm old hL hL₀ hZ (fun e he => by simpa [old] using hZc e he)
      (fun e he => by simpa [old] using List.mem_map_of_mem (f := Prod.fst) he)
  calc gapSum gapLen (A X) = gapSum gapLen ((A (X ++ Y)).filter old) := by rw [hfilter]
    _ ≤ gapSum gapLen (A (X ++ Y)) :=
      gapSum_filter_le old (F := gapLen) (F₀ := gapLen)
        (List.pairwise_of_forall fun x y => (abs_nonneg _ : 0 ≤ gapLen x y)).isChain
        fun a b m _ _ _ _ => gapLen_le_gapSum a b m

/-! ### Padding -/

/-- **Padding.** For reals `a < b`, every list `l`, and every `m`, there are `m` distinct reals
strictly between `a` and `b` that do not belong to `l`: the interval is infinite and `l` is
finite. -/
theorem exists_padding {a b : ℝ} (hab : a < b) (l : List ℝ) (m : ℕ) :
    ∃ p : List ℝ, p.length = m ∧ p.Nodup ∧ ∀ x ∈ p, a < x ∧ x < b ∧ x ∉ l := by
  have hinf : (Set.Ioo a b \ {x | x ∈ l}).Infinite :=
    (Set.Ioo_infinite hab).sdiff l.finite_toSet
  obtain ⟨T, hT, hcard⟩ := hinf.exists_subset_card_eq m
  refine ⟨T.toList, by rw [Finset.length_toList, hcard], T.nodup_toList, fun x hx => ?_⟩
  have hx' := hT (Finset.mem_toList.1 hx)
  exact ⟨hx'.1.1, hx'.1.2, hx'.2⟩

end ArraySpace

open ArraySpace

universe v

/-! ### The theorems -/

/-- **Randomized algorithms in the array model need more than `n ^ (1 + 1 / (32 c + 3))` cells.**
Let `c ≥ 1`. For every large enough horizon `n`, every randomized online algorithm for online
metric TSP in the array model on the real line that uses only the cells below
`n ^ (1 + 1 / (32 c + 3))` fails to be `c`-competitive in expectation: there are an input `xs` of
exactly `n` distinct requests, all in `[0, 1]`, and an ordering `t` of its requests such that the
expected length of the path read from the final array, after all the requests of `xs`, exceeds
`c` times the length of `t`.

The randomized algorithm is a probability space `(Ω, μ)` and, for every outcome `ω`, a
deterministic online algorithm `A ω` in the array model: one irrevocable write into an empty cell
per arrival, contents listed in increasing order of cells, every cell below
`n ^ (1 + 1 / (32 c + 3))`, every request held once. The contents of the array are a discrete
random variable: the sets `{ω | A ω xs = L}` are measurable. The input `xs` is fixed in advance:
it depends on the law of the algorithm but not on the outcome `ω`.

Proof: `randomized_array_space_lower_bound_prefix` gives a bad input `xs₀` of at most `n - 2`
distinct requests in `(0, 1)` and an ordering `t₀` of them. It has at least two requests, since
otherwise the expected length would be `0`. Let `lo < hi` be its smallest and largest requests;
then `xs` is `xs₀` followed by `n - xs₀.length` distinct new requests between `lo` and `hi`
(`exists_padding`), and `t` visits the requests of `xs` in increasing order. Its length is at most
`hi - lo`, which is at most the length of `t₀`, while the path read from the array only gets
longer when the new requests arrive (`spaceLinearLength_le_append`). -/
theorem randomized_array_space_lower_bound {c : ℝ} (hc : 1 ≤ c) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀,
      ∀ {Ω : Type v} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
        [MeasureTheory.IsProbabilityMeasure μ] (A : Ω → List ℝ → List (ℕ × ℝ)),
        (∀ (ω : Ω) (xs : List ℝ) (x : ℝ), xs.length < n →
          ∃ k : ℕ, k ∉ (A ω xs).map Prod.fst ∧ (A ω (xs ++ [x])).Perm ((k, x) :: A ω xs)) →
        (∀ (ω : Ω) (xs : List ℝ), xs.length ≤ n →
          (A ω xs).Pairwise (fun a b => a.1 < b.1) ∧
          (∀ a ∈ A ω xs, (a.1 : ℝ) < (n : ℝ) ^ (1 + 1 / (32 * c + 3))) ∧
          ((A ω xs).map Prod.snd).Perm xs) →
        (∀ (xs : List ℝ) (L : List (ℕ × ℝ)), MeasurableSet {ω | A ω xs = L}) →
        ∃ xs t : List ℝ, xs.length = n ∧ xs.Nodup ∧ (∀ x ∈ xs, 0 ≤ x ∧ x ≤ 1) ∧ t.Perm xs ∧
          c * spaceLinearLength t < ∫ ω, spaceLinearLength ((A ω xs).map Prod.snd) ∂μ := by
  classical
  obtain ⟨n₀, hn₀⟩ := randomized_array_space_lower_bound_prefix hc
  refine ⟨n₀, fun n hn Ω _ μ _ A hW hF hmeas => ?_⟩
  obtain ⟨xs₀, t₀, hlen, hnd, hbd, ht₀, hlt⟩ := hn₀ n hn μ A hW hF hmeas
  have hA : IsRandomArrayAlg n ((n : ℝ) ^ (1 + 1 / (32 * c + 3))) A :=
    ⟨fun ω => hW ω, fun ω => hF ω, hmeas⟩
  have hc₀ : 0 ≤ c := by linarith
  -- the bad prefix has at least two requests
  have htwo : 1 < xs₀.length := by
    by_contra hle
    push Not at hle
    have h₀ : ∀ ω, spaceLinearLength ((A ω xs₀).map Prod.snd) = 0 := fun ω =>
      spaceLinearLength_eq_zero (by rw [((hF ω xs₀ (by omega)).2.2).length_eq]; exact hle)
    simp only [h₀, integral_zero] at hlt
    linarith [mul_nonneg hc₀ (spaceLinearLength_nonneg t₀)]
  -- its smallest and largest requests
  set s := xs₀.toFinset
  have hcard : 1 < s.card := by rw [List.toFinset_card_of_nodup hnd]; exact htwo
  have hs : s.Nonempty := Finset.card_pos.1 (by omega)
  set lo := s.min' hs
  set hi := s.max' hs
  have hlohi : lo < hi := Finset.min'_lt_max'_of_card s hcard
  have hlo : lo ∈ xs₀ := List.mem_toFinset.1 (Finset.min'_mem s hs)
  have hhi : hi ∈ xs₀ := List.mem_toFinset.1 (Finset.max'_mem s hs)
  have hmem : ∀ x ∈ xs₀, lo ≤ x ∧ x ≤ hi := fun x hx =>
    ⟨Finset.min'_le s x (List.mem_toFinset.2 hx), Finset.le_max' s x (List.mem_toFinset.2 hx)⟩
  -- the padded input
  obtain ⟨p, hplen, hpnd, hp⟩ := exists_padding hlohi xs₀ (n - xs₀.length)
  have hxs : ∀ x ∈ xs₀ ++ p, lo ≤ x ∧ x ≤ hi := by
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact hmem x hx
    · exact ⟨(hp x hx).1.le, (hp x hx).2.1.le⟩
  set t := (xs₀ ++ p).insertionSort (· ≤ ·)
  have ht : t.Perm (xs₀ ++ p) := List.perm_insertionSort _ _
  have hsorted : t.Pairwise (· ≤ ·) := List.pairwise_insertionSort _ _
  -- visiting the padded input in increasing order costs at most `hi - lo`
  have h₁ : spaceLinearLength t ≤ hi - lo := by
    match t, ht, hsorted with
    | [], _, _ => simp only [spaceLinearLength]; linarith
    | a :: l, ht, hsorted =>
      have ha := (hxs a (ht.subset List.mem_cons_self)).1
      have := spacePathLength_le_of_sorted l a hsorted fun x hx => (hxs x (ht.subset hx)).2
      simp only [spaceLinearLength]
      linarith
  -- which is at most the length of `t₀`
  have h₂ : hi - lo ≤ spaceLinearLength t₀ := by
    have := dist_le_spaceLinearLength t₀ hi (ht₀.symm.subset hhi) lo (ht₀.symm.subset hlo)
    rwa [Real.dist_eq, abs_of_pos (by linarith)] at this
  -- the path read from the array only gets longer
  have h₃ : ∫ ω, spaceLinearLength ((A ω xs₀).map Prod.snd) ∂μ ≤
      ∫ ω, spaceLinearLength ((A ω (xs₀ ++ p)).map Prod.snd) ∂μ :=
    expect_mono (f := fun L => spaceLinearLength (L.map Prod.snd))
      (g := fun L => spaceLinearLength (L.map Prod.snd)) hA (by omega)
      (by rw [List.length_append, hplen]; omega)
      fun ω => spaceLinearLength_le_append (hA.writesOnce ω) (hA.fits ω) (by rw [hplen]; omega)
  refine ⟨xs₀ ++ p, t, by rw [List.length_append, hplen]; omega,
    List.nodup_append.2 ⟨hnd, hpnd, fun x hx y hy hxy => (hp y hy).2.2 (hxy ▸ hx)⟩,
    fun x hx => ?_, ht, ?_⟩
  · have := hxs x hx
    have := (hbd lo hlo).1
    have := (hbd hi hhi).2
    constructor <;> linarith
  · calc c * spaceLinearLength t ≤ c * spaceLinearLength t₀ :=
          mul_le_mul_of_nonneg_left (by linarith) hc₀
      _ < _ := hlt
      _ ≤ _ := h₃

/-- **The lower bound with a known optimum.** Let `c ≥ 1`. For every large enough horizon `n`,
every randomized online algorithm as in `randomized_array_space_lower_bound` fails to be
`c`-competitive in expectation when every prefix of the input is compared with its own optimum,
even if the algorithm knows in advance that the input consists of `n` distinct requests in
`[0, 1]` among which are `0` and `1`, so that the optimum of the whole input is `1`: there are
such an input `xs`, a prefix `xs.take k` of it, and an ordering `t` of the requests of the prefix
such that the expected length of the path read from the array after the prefix exceeds `c` times
the length of `t`.

Proof: the input `xs₀` of `randomized_array_space_lower_bound_prefix` has at most `n - 2`
distinct requests in `(0, 1)`; it is followed by `0` and `1`, and then by `n - xs₀.length - 2`
distinct new requests in `(0, 1)` (`exists_padding`), and the prefix is `xs₀`. -/
theorem randomized_array_space_lower_bound_known_optimum {c : ℝ} (hc : 1 ≤ c) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀,
      ∀ {Ω : Type v} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
        [MeasureTheory.IsProbabilityMeasure μ] (A : Ω → List ℝ → List (ℕ × ℝ)),
        (∀ (ω : Ω) (xs : List ℝ) (x : ℝ), xs.length < n →
          ∃ k : ℕ, k ∉ (A ω xs).map Prod.fst ∧ (A ω (xs ++ [x])).Perm ((k, x) :: A ω xs)) →
        (∀ (ω : Ω) (xs : List ℝ), xs.length ≤ n →
          (A ω xs).Pairwise (fun a b => a.1 < b.1) ∧
          (∀ a ∈ A ω xs, (a.1 : ℝ) < (n : ℝ) ^ (1 + 1 / (32 * c + 3))) ∧
          ((A ω xs).map Prod.snd).Perm xs) →
        (∀ (xs : List ℝ) (L : List (ℕ × ℝ)), MeasurableSet {ω | A ω xs = L}) →
        ∃ xs : List ℝ, xs.length = n ∧ xs.Nodup ∧ (∀ x ∈ xs, 0 ≤ x ∧ x ≤ 1) ∧ (0 : ℝ) ∈ xs ∧
          (1 : ℝ) ∈ xs ∧ ∃ k ≤ n, ∃ t : List ℝ, t.Perm (xs.take k) ∧
            c * spaceLinearLength t <
              ∫ ω, spaceLinearLength ((A ω (xs.take k)).map Prod.snd) ∂μ := by
  obtain ⟨n₀, hn₀⟩ := randomized_array_space_lower_bound_prefix hc
  refine ⟨n₀, fun n hn Ω _ μ _ A hW hF hmeas => ?_⟩
  obtain ⟨xs₀, t₀, hlen, hnd, hbd, ht₀, hlt⟩ := hn₀ n hn μ A hW hF hmeas
  obtain ⟨p, hplen, hpnd, hp⟩ := exists_padding zero_lt_one xs₀ (n - xs₀.length - 2)
  have hnd' : (0 :: 1 :: p).Nodup := by
    refine List.nodup_cons.2 ⟨fun h => ?_, List.nodup_cons.2 ⟨fun h => ?_, hpnd⟩⟩
    · rcases List.mem_cons.1 h with h | h
      · exact zero_ne_one h
      · exact lt_irrefl _ (hp 0 h).1
    · exact lt_irrefl _ (hp 1 h).2.1
  have hdisj : ∀ x ∈ xs₀, ∀ y ∈ 0 :: 1 :: p, x ≠ y := by
    intro x hx y hy hxy
    subst hxy
    rcases List.mem_cons.1 hy with h | hy
    · exact (hbd x hx).1.ne' h
    rcases List.mem_cons.1 hy with h | hy
    · exact (hbd x hx).2.ne h
    · exact (hp x hy).2.2 hx
  refine ⟨xs₀ ++ 0 :: 1 :: p, ?_, List.nodup_append.2 ⟨hnd, hnd', hdisj⟩, fun x hx => ?_,
    by simp, by simp, xs₀.length, by omega, t₀, by rw [List.take_left]; exact ht₀,
    by rw [List.take_left]; exact hlt⟩
  · simp only [List.length_append, List.length_cons, hplen]
    omega
  · rcases List.mem_append.1 hx with hx | hx
    · exact ⟨(hbd x hx).1.le, (hbd x hx).2.le⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨le_rfl, zero_le_one⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨zero_le_one, le_rfl⟩
    · exact ⟨(hp x hx).1.le, (hp x hx).2.1.le⟩

end DeterministicInsertion.LowerBound
