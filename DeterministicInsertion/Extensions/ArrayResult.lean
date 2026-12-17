module

public import DeterministicInsertion.Extensions.ArrayConstants
public import DeterministicInsertion.Extensions.ArrayCost
public import DeterministicInsertion.Extensions.ArrayRelabel

/-! Theorem thm:array (Polynomial space): one irrevocable write per arrival, with exact execution
and polynomial work. -/

@[expose] public section

namespace DeterministicInsertion.Extension

theorem Layout.single_write {α : Type*} {l r : Layout α} {xs : List α} {x : α}
    (hl : l.Ordered) (hr : r.Ordered) (he : l ⊆ r)
    (hp : l.word.Perm xs) (hq : r.word.Perm (xs ++ [x])) :
    ∃ c : ℕ, c ∉ l.map Prod.fst ∧ r.Perm ((c,x) :: l) := by
  have hl' : l.Nodup := hl.nodup
  obtain ⟨mid,hm,hs⟩ := List.subperm_iff.mp (hl'.subperm he)
  obtain ⟨out,hout⟩ := hs.exists_perm_append
  have ht := hm.symm.trans hout
  have hlen := ht.length_eq
  have h₀ := hp.length_eq
  have h₁ := hq.length_eq
  simp only [Layout.word, List.length_map, List.length_append, List.length_singleton] at hlen h₀ h₁
  obtain ⟨⟨c,y⟩,rfl⟩ := List.length_eq_one_iff.mp (show out.length = 1 by omega)
  have h' := (ht.map Prod.snd).symm.trans hq
  rw [List.map_append, List.map_singleton] at h'
  have hxy : y = x := List.singleton_perm_singleton.mp
    ((List.perm_append_left_iff xs).mp ((hp.symm.append_right [y]).trans h'))
  subst y
  have ht' := ht.trans (List.perm_append_singleton (c,x) l)
  have hn : (r.map Prod.fst).Nodup := List.pairwise_map.mpr (hr.imp fun h => ne_of_lt h)
  have hc := (ht'.map Prod.fst).nodup_iff.mp hn
  exact ⟨c, (List.nodup_cons.mp hc).1, ht'⟩

theorem arrayLayout_single_write {α : Type*} [MetricSpace α] [DecidableEq α] {q n : ℕ}
    (hq : 0 < q) (xs : List α) (x : α) (hlen : xs.length < n) :
    ∃ c : ℕ, c ∉ (arrayLayout q n xs).map Prod.fst ∧
      (arrayLayout q n (xs ++ [x])).Perm ((c,x) :: arrayLayout q n xs) := by
  have hn : 0 < n := by omega
  have hl := arrayLayout_valid q n hq hn (le_refl (3 / (q : ℝ))) hlen.le
  have hr := arrayLayout_valid q n hq hn (le_refl (3 / (q : ℝ)))
    (show (xs ++ [x]).length ≤ n by simp; omega)
  exact Layout.single_write hl.1 hr.1 (arrayLayout_legal q n hq hn xs x hlen) hl.2.2.1 hr.2.2.1

universe u

/-- Polynomial space for online metric TSP (Theorem thm:array). The comparisons to
offline paths range over all permutations, not an optimal path supplied to the
algorithm. The rational implementation uses the same irrevocable allocator, and its work on `n`
arrivals, counted along its code (`arrayPrefixWork`), is at most `arrayPolynomial q n B`, a
polynomial in `n` and `B` for fixed `q`, of degree `7` in `n` and `4` in `B`
(`arrayPolynomial_le`). The parameter is `q = arrayParameter δ = ⌈3 / δ⌉`, and the constant is
`C = arrayRatio q`; for `δ ≤ 1` it is at most `exp (144 / δ ^ 2)` (`arrayRatio_parameter_bounds`,
which also shows that it is at least `exp (50 / δ ^ 2)`). -/
theorem polynomial_array_online_tsp {δ : ℝ} (hδ : 0 < δ) :
    ∃ (q : ℕ) (C : ℝ), 0 < q ∧ 0 < C ∧
      (∀ {Y : Type u} [MetricSpace Y] [DecidableEq Y] (n : ℕ) (xs : List Y) (x : Y), xs.length < n →
        ∃ c : ℕ, c ∉ (arrayLayout q n xs).map Prod.fst ∧
          (arrayLayout q n (xs ++ [x])).Perm ((c,x) :: arrayLayout q n xs)) ∧
      (∀ {Y : Type u} [MetricSpace Y] [DecidableEq Y] (n : ℕ) (xs : List Y), 0 < n → xs.length ≤ n →
        (arrayLayout q n xs).Ordered ∧ (arrayLayout q n xs).Fits ⌊(n : ℝ) ^ (1+δ)⌋₊ ∧
          (arrayLayout q n xs).word.Perm xs ∧
          ∀ t, t.Perm xs → linearLength (arrayLayout q n xs).word ≤ C * linearLength t) ∧
      (∀ {Y Z : Type u} [MetricSpace Y] [MetricSpace Z] [DecidableEq Y] [DecidableEq Z]
          (n : ℕ) (xs : List Y) (f : Y → Z),
        (∀ a ∈ xs, ∀ b ∈ xs, dist (f a) (f b) = dist a b) →
          arrayLayout q n (xs.map f) = (arrayLayout q n xs).relabel f) ∧
      (∀ {Y : Type u} [MetricSpace Y] [DecidableEq Y] (n : ℕ) (xs : List Y)
          (d : Y → Y → BinaryDistance), 0 < n → xs.length ≤ n →
        (∀ a b, ((d a b).value : ℝ) = dist a b) → (∀ a b, 0 < (d a b).den) →
          binaryArray d q n xs = some (arrayLayout q n xs) ∧
          ∀ B, (∀ a ∈ xs, ∀ b ∈ xs, (d a b).width ≤ B) →
            arrayPrefixWork d q n B xs ≤ arrayPolynomial q n B) ∧
      (δ ≤ 1 → C ≤ Real.exp (144 / δ ^ 2)) := by
  obtain ⟨hq, hqδ⟩ := arrayParameter_spec hδ
  let q := arrayParameter δ
  refine ⟨q, arrayRatio q, hq, arrayRatio_pos q, ?_⟩
  exact ⟨fun {_} [_] [_] _ xs x h => arrayLayout_single_write hq xs x h,
    fun {_} [_] [_] n _ hn hl => arrayLayout_valid q n hq hn hqδ hl,
    fun {_ _} [_] [_] [_] [_] n _ _ h => arrayLayout_relabel q n h,
    fun {_} [_] [_] _ xs d hn hl hval hden =>
      ⟨binaryArray_eq d hval hden hq hn xs,
        fun _ h => arrayPrefixWork_polynomial d hval hden hq hn hl h⟩,
    fun hδ1 => (arrayRatio_parameter_bounds hδ hδ1).2⟩

end DeterministicInsertion.Extension
