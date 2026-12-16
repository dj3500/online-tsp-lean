module

public import DeterministicInsertion.Extensions.BatchPositions

/-! The representative and actual request costs of one grouped batch. -/

@[expose] public section

open Finset
open scoped Classical

namespace DeterministicInsertion.Extension

variable {V Y : Type*} [Fintype V] [MetricSpace Y]

omit [Fintype V] in
theorem grouped_overflow_pos (T : LevelTree V Y) (base : ℤ) (g : ℕ) :
    0 < (groupedRouting T base g).overflow := by
  have h := Nat.le_ceil ((2 : ℝ) * scale g)
  have he : (0 : ℝ) < overflowCount g := by
    change 0 < (⌈(2 : ℝ) * scale g⌉₊ : ℝ)
    linarith [scale_pos (g : ℤ)]
  exact_mod_cast he

omit [Fintype V] in
private theorem grouped_routed_order (T : LevelTree V Y) (base : ℤ) (g : ℕ)
    (l : List (CopyId V)) (hbottom : ∀ a ∈ l, T.At base a.node)
    {v : Routing.Node V} (hv : 0 < v.1)
    (hord : BlockOrdered T g (bandLevel base g v.1) v.2)
    {a b : V} (ha : a ∈ (groupedRouting T base g).history l v)
    (hb : b ∈ (groupedRouting T base g).history l v) (h : T.key a < T.key b) :
    (groupedRouting T base g).bin (v.1 - 1) a < (groupedRouting T base g).bin (v.1 - 1) b := by
  let C := groupedRouting T base g
  let i := v.1 - 1
  have hi : i + 1 = v.1 := Nat.sub_add_cancel hv
  have hlev : bandLevel base g v.1 - g = bandLevel base g i := bandLevel_sub base g hv
  have aux (x : V) (hx : x ∈ C.history l v) :
      InBlock T v.2 (bandLevel base g v.1) (bandLevel base g v.1 - g) x ∧
      C.bin i x = preferredSlot T g (bandLevel base g v.1) v.2 x := by
    obtain ⟨z,hz,rfl,he⟩ := C.mem_childHistory.mp hx
    have hAt := grouped_active T base g hbottom i z.node (C.mem_active.mpr ⟨z,hz,rfl⟩)
    have hparent : T.ancestor (bandLevel base g i) (bandLevel base g v.1) z.node = v.2 := by
      change T.ancestor (bandLevel base g i) (bandLevel base g (i+1)) z.node = v.2 at he
      rwa [hi] at he
    have hbin := grouped_bin T base g hAt
    rw [hi, he] at hbin
    exact ⟨by rw [hlev]; exact ⟨hAt,hparent⟩, hbin⟩
  obtain ⟨ha',ha⟩ := aux a ha
  obtain ⟨hb',hb⟩ := aux b hb
  change C.bin i a < C.bin i b
  rw [ha,hb]
  exact hord _ _ ha' hb' h

/-- Proposition E2.6, for the actual cell ordering of the grouped routing
of a batch. `request` supplies the original location of a leaf copy. -/
theorem grouped_batch_path_cost (F : TourFrame Y) (T : LevelTree V Y)
    (base : ℤ) (g h N : ℕ) (hg : 0 < g) (hh : 0 < h)
    (l : List (CopyId V)) (hl : l ≠ []) (hn : l.Nodup) (hN : l.length ≤ N)
    (hbottom : ∀ a ∈ l, T.At base a.node)
    (hTop : ∀ p, T.At (bandLevel base g h) p → p = T.root)
    (hbirth : ∀ p, p ≠ T.root → T.birth p ≤ bandLevel base g h)
    (hsite : ∀ p, T.point p ∈ F.sites)
    (hsc : ∀ j ∈ Finset.Icc base (bandLevel base g h), scale j ≤ F.length)
    (hband₀ : scale (bandLevel base g h) ≤ F.length)
    (hband₁ : F.length < (3 / 2) * scale (bandLevel base g h))
    (hfloor : N * scale base ≤ scale (bandLevel base g h))
    (Z : ℤ → Finset Y)
    (hnet : ∀ j ∈ Finset.Icc base (bandLevel base g h), ∀ z ∈ F.sites, ¬ F.Regular z j →
      ∃ a ∈ Z j, dist a z ≤ 4096 * scale j)
    (hZ : ∑ j ∈ Finset.Icc base (bandLevel base g h), scale j * (Z j).card ≤ exceptionalConstant * F.length)
    (guide : List V) (hgN : guide.Nodup) (hall : ∀ p, p ∈ guide)
    (hgOrder : guide.Pairwise fun a b => T.key a ≤ T.key b)
    (hgL : listCycleLength (guide.map T.point) ≤ F.length)
    (request : CopyId V → Y) (hclose : ∀ a ∈ l, dist (request a) (T.point a.node) ≤ 3 * scale base)
    {incoming : ℝ} (hinc : incoming ≤ F.length / 2) :
    incoming + linearLength (((groupedRouting T base g).positions l h T.root).map
      (fun a => request a.1)) ≤ batchConstant g * F.length := by
  let C := groupedRouting T base g
  have hroot := grouped_top T base g hl hbottom hTop
  let ordered := fun v : Routing.Node V => BlockOrdered T g (bandLevel base g v.1) v.2
  let B := C.copyBudget l h g base hh T.root hroot ordered
  have hQ := grouped_overflow_pos T base g
  have hD := grouped_disorder_budget T base g F l h hh hg hbottom hroot hsite hbirth hsc Z hnet hZ
  have hord (v : Routing.Node V) (hv : v ∈ C.internal l h) (ho : ordered v)
      (a : V) (ha : a ∈ C.history l v) (b : V) (hb : b ∈ C.history l v) (h : T.key a < T.key b) :
      C.bin (v.1 - 1) a < C.bin (v.1 - 1) b := grouped_routed_order T base g l hbottom
      (C.mem_internal.mp hv).1 ho ha hb h
  have hof (v : Routing.Node V) (hv : v ∈ C.internal l h) (ho : ordered v) :
      Set.InjOn (C.bin (v.1 - 1)) {x | x ∈ C.history l v} := by
    intro a ha b hb he
    rcases lt_trichotomy (T.key a) (T.key b) with h | h | h
    · exact (ne_of_lt (hord v hv ho a ha b hb h) he).elim
    · exact T.key_inj h
    · exact (ne_of_lt (hord v hv ho b hb a ha h) he.symm).elim
  have hE := (C.forest_overflow l hh hn T.root hroot ordered rfl (grouped_bin_bound T base g) hof
    hN hband₀ hband₁ hfloor hD).1
  have hdiam (v : Routing.Node V) (hv : v ∈ C.internal l h) (a : CopyId V) (ha : a ∈ l)
      (b : CopyId V) (hb : b ∈ l) (h₀ : C.climb 0 v.1 a.node = v.2)
      (h₁ : C.climb 0 v.1 b.node = v.2) :
      dist (T.point a.node) (T.point b.node) ≤ 6 * scale (bandLevel base g v.1) := by
    have hlev : base ≤ bandLevel base g v.1 := le_add_of_nonneg_right (by positivity)
    have hx := T.ancestor_dist_diff hlev (hbottom a ha)
    have hy := T.ancestor_dist_diff hlev (hbottom b hb)
    rw [← grouped_climb T base g v.1 a.node,h₀] at hx
    rw [← grouped_climb T base g v.1 b.node,h₁] at hy
    have ht := dist_triangle (T.point a.node) (T.point v.2) (T.point b.node)
    rw [dist_comm (T.point v.2) (T.point b.node)] at ht
    linarith [scale_pos base]
  have hcmp := C.routed_batch_delta l T.point T.key T.key_inj h g base hh T.root hroot hn
    (grouped_bin_bound T base g) ordered hord hdiam
  have hroot' : T.root ∈ C.active l h := by rw [hroot]; exact Finset.mem_singleton_self _
  have hguide := (grouped_guide_short T base g l hbottom h hroot' guide hgN hall hgOrder).trans hgL
  let P := (C.positions l h T.root).map (fun q => (request q.1,T.point q.1.node))
  have hperm := C.positions_perm l h T.root hroot hn hQ (grouped_bin_bound T base g)
  have hP : P.length ≤ N := by simpa [P] using hperm.length_eq.trans_le hN
  have hP' : ∀ q ∈ P, dist q.1 q.2 ≤ 3 * scale base := by
    rintro q hq
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hq
    exact hclose _ (hperm.mem_iff.mp (List.mem_map_of_mem ha))
  have hPm : P.map Prod.snd = (C.nodeRead l T.point ⟨h,T.root⟩).word := by
    simp only [P,List.map_map,Function.comp_def]
    exact C.positions_word l T.point h hroot'
  have hPf : P.map Prod.fst = (C.positions l h T.root).map (fun a => request a.1) := by
    simp only [P,List.map_map,Function.comp_def]
  rw [← hPf]
  refine batch_path_cost g F.nonneg (scale_pos base).le (hfloor.trans hband₀) P hP hP'
    hguide hinc hD ⟨_,hE,?_⟩
  rw [hPm]
  exact hcmp

end DeterministicInsertion.Extension
