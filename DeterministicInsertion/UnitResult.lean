module

public import DeterministicInsertion.UnitCost

/-!
# Correctness and running time of the unit-cost implementation

The implementation of `UnitCost` returns exactly the tour `onlineTour xs` of the formal
algorithm for every input, repetitions allowed (`unitTour_eq`), whenever the level oracle is
correct (`IsLevelOracle`). Whatever the answers of the oracle, it processes the `t`-th request
with at most `58 t` unit operations (`unitOps_le`), hence the first `t` requests with at most
`58 t²` operations (`unitWork_le`). `deterministic_online_metric_tsp_unit_cost` bundles these
facts with the properties of `onlineTour`.

The proof follows the paragraphs on repeated requests, on computing the level and the parent,
and on maintaining the tour in the section on running time:
1. *Computing the level and the parent* (`State.select_eq_of_least`): the smallest proposal, made
   by the oldest node that makes it, is the level and the parent chosen by Step 1. Indeed, a node
   `p ∈ N_j` with `d(p, x) ≤ r_j` proposes a level at most `j` (`proposedLevel_le`), and every
   proposal qualifies in Step 1 (`proposedLevel_spec`).
2. *Maintaining the tour* (`UnitState.Represents`): the tree of the implementation describes the
   state of the formal algorithm. Its traversal lists the entries of the formal state, in the same
   order, and every node stores the number of requests at its location. Since the traversal lists
   entries in the tour order (`TourTree.WF.entries_pairwise`), it lists the entries of the new
   formal state after a new node has been attached below its parent: both lists are sorted by key
   and have the same elements (`UnitState.Represents.update`).
3. *Repeated requests*: a request at distance `0` from a node adds a copy to the run of that node,
   as `expand` does in `onlineTour` (`UnitState.Represents.write_eq`).
4. *Running time* (`UnitState.Shape`): every pass costs a bounded number of operations per unit of
   size of the tree (`UnitState.update_ops`, `TourTree.write_ops`), and a tree with `k` nodes has
   size below `3k` (`TourTree.WF.size_le`). After `t` requests, whatever the answers of the
   oracle, the tree has at most `t` nodes and stores at most `t` copies
   (`UnitState.Shape.update`).
-/

@[expose] public section

namespace DeterministicInsertion

open Counted ScanState

variable {α : Type*} [MetricSpace α]

/-! ### The level oracle and the proposals -/

/-- A level oracle returns, for every distance `d > 0`, the level `j` with `r_{j-1} < d ≤ r_j`. -/
def IsLevelOracle (lev : ℝ → ℤ) : Prop :=
  ∀ d : ℝ, 0 < d → scale (lev d - 1) < d ∧ d ≤ scale (lev d)

/-- For a level oracle, `j_d ≤ j` exactly when `d ≤ r_j`. -/
theorem IsLevelOracle.le_iff {lev : ℝ → ℤ} (h : IsLevelOracle lev) {d : ℝ} (hd : 0 < d) (j : ℤ) :
    lev d ≤ j ↔ d ≤ scale j := by
  constructor
  · intro hj
    exact (h d hd).2.trans (scale_strictMono.monotone hj)
  · intro hj
    by_contra! hlt
    exact (not_lt_of_ge (hj.trans (scale_strictMono.monotone (by omega : j ≤ lev d - 1))))
      (h d hd).1

/-- Level oracles exist: `roundUp`. -/
theorem isLevelOracle_roundUp : IsLevelOracle fun d => if h : 0 < d then roundUp d h else 0 := by
  intro d hd
  simp only [dite_eq_left hd]
  exact roundUp_spec d hd

/-- A proposed level qualifies in Step 1: the node is present at that level and within the radius
of that level. -/
theorem proposedLevel_spec {lev : ℝ → ℤ} (hlev : IsLevelOracle lev) {x p : α} {b : WithTop ℤ}
    {j : ℤ} (h : proposedLevel lev x p b = some j) :
    0 < dist p x ∧ (j : WithTop ℤ) ≤ b ∧ scale (j - 1) < dist p x ∧ dist p x ≤ scale j := by
  unfold proposedLevel at h
  split_ifs at h with h0 hb
  cases h
  have hpos : 0 < dist p x := lt_of_le_of_ne dist_nonneg (Ne.symm h0)
  exact ⟨hpos, hb, hlev _ hpos⟩

/-- A node present at level `j` and within distance `r_j` of `x` proposes a level at most `j`. -/
theorem proposedLevel_le {lev : ℝ → ℤ} (hlev : IsLevelOracle lev) {x p : α} {b : WithTop ℤ} {j : ℤ}
    (hd : 0 < dist p x) (hb : (j : WithTop ℤ) ≤ b) (hj : dist p x ≤ scale j) :
    ∃ k, proposedLevel lev x p b = some k ∧ k ≤ j := by
  have hk := (hlev.le_iff hd j).mpr hj
  refine ⟨lev (dist p x), ?_, hk⟩
  unfold proposedLevel
  rw [ite_eq_right hd.ne', ite_eq_left ((WithTop.coe_le_coe.mpr hk).trans hb)]

/-- **Computing the level and the parent.** If the entry `c` proposes the level `j`, and every
proposal `(k, p)` of an entry `p` satisfies `(j, age c) ≤ (k, age p)` lexicographically, then `j`
is the level and `c` the center chosen by Step 1 (`State.select`). -/
theorem State.select_eq_of_least {lev : ℝ → ℤ} (hlev : IsLevelOracle lev) {s : State α}
    (hs : s.AgesDistinct) {x : α} (hx : s.Fresh x) {c : Entry α} {j : ℤ} (hc : c ∈ s.entries)
    (hj : proposedLevel lev x c.point c.birth = some j)
    (hmin : ∀ p ∈ s.entries, ∀ k, proposedLevel lev x p.point p.birth = some k →
      toLex (j, c.age) ≤ toLex (k, p.age)) :
    s.select x hx = ⟨j, c⟩ := by
  obtain ⟨hc', hat', -, hle', hmin'⟩ := s.select_spec x hx
  obtain ⟨-, hjb, -, hjd⟩ := proposedLevel_spec hlev hj
  obtain ⟨k', hk', hk'le⟩ := proposedLevel_le hlev (s.dist_pos_of_fresh hx hc') hat' hle'
  have h₁ := hmin _ hc' k' hk'
  obtain ⟨h₂, h₃⟩ := hmin' c hc j hjb hjd
  rw [Prod.Lex.toLex_le_toLex] at h₁
  have hl : (s.select x hx).level = j := by
    rcases h₁ with h₁ | ⟨h₁, -⟩ <;> omega
  have ha : (s.select x hx).center.age = c.age := by
    rcases h₁ with h₁ | ⟨-, h₁⟩
    · omega
    · exact le_antisymm (h₃ hl) h₁
  have hcen := hs _ hc' _ hc ha
  change (⟨(s.select x hx).level, (s.select x hx).center⟩ : Offer α) = ⟨j, c⟩
  rw [hl, hcen]

/-! ### The state of the formal algorithm -/

/-- The formal algorithm processes the requests one by one. -/
theorem onlineCore_append (xs : List α) (x : α) :
    onlineCore (xs ++ [x]) = onlineStep (onlineCore xs) x := by
  change (xs ++ [x]).foldl onlineStep none = _
  rw [List.foldl_append]
  rfl

/-- The formal algorithm has a state after every nonempty list of requests. -/
theorem onlineCore_eq_none {xs : List α} (h : onlineCore xs = none) : xs = [] := by
  induction xs using List.reverseRecOn with
  | nil => rfl
  | append_singleton ys y _ =>
    rw [onlineCore_append] at h
    cases hc : onlineCore ys with
    | none => rw [hc] at h; cases h
    | some s =>
      rw [hc] at h
      by_cases hf : s.Fresh y <;> simp [onlineStep, hf] at h

/-- Every request is the location of a node. -/
theorem onlineCore_mem_tour [DecidableEq α] {xs : List α} {s : State α}
    (h : onlineCore xs = some s) {y : α} (hy : y ∈ xs) : y ∈ s.tour := by
  have hne : xs ≠ [] := by rintro rfl; simp [onlineCore] at h
  obtain ⟨ds, u, hu⟩ := RunsWithCopies.exists hne
  rw [hu.core] at h
  obtain rfl := Option.some.inj h
  exact hu.distinct.perm.mem_iff.mpr ((hu.mem_support y).mpr hy)

/-! ### The invariant -/

/-- The state `T` of the implementation represents the state `s` of the formal algorithm after the
requests `xs`: the children lists are increasing (`TourTree.WF`); the traversal lists the entries
of `s`, in the order of `s` (with the addresses computed along the tree); `T` counts the nodes;
and every node stores the number of requests at its location. -/
structure UnitState.Represents [DecidableEq α] (xs : List α) (T : UnitState α) (s : State α) :
    Prop where
  wf : T.tree.WF
  entries : T.tree.entries [] = s.entries
  size : T.size = s.entries.length
  copies : ∀ q ∈ T.tree.labeled [], q.1.copies = xs.count q.1.point

omit [MetricSpace α] in
/-- Every node visited by the traversal describes an entry of the formal state. -/
theorem UnitState.Represents.mem_entries [DecidableEq α] {xs : List α} {T : UnitState α}
    {s : State α} (hT : T.Represents xs s) {q : TreeNode α × List OrderToken}
    (hq : q ∈ T.tree.labeled []) :
    q.1.entry q.2 ∈ s.entries := by
  rw [← hT.entries]
  exact List.mem_map_of_mem hq

omit [MetricSpace α] in
/-- Every entry of the formal state is described by a node visited by the traversal. -/
theorem UnitState.Represents.exists_of_mem [DecidableEq α] {xs : List α} {T : UnitState α}
    {s : State α} (hT : T.Represents xs s) {e : Entry α} (he : e ∈ s.entries) :
    ∃ q ∈ T.tree.labeled [], q.1.entry q.2 = e := by
  rw [← hT.entries] at he
  exact List.mem_map.mp he

omit [MetricSpace α] in
/-- **Repeated requests.** The traversal lists every location as often as it was requested: it
writes `onlineTour`, which is `expand xs s.tour`. -/
theorem UnitState.Represents.write_eq [DecidableEq α] {xs : List α} {T : UnitState α} {s : State α}
    (hT : T.Represents xs s) : (T.tree.write []).val = expand xs s.tour := by
  rw [TourTree.write_val T.tree [] [], List.append_nil, State.tour, ← hT.entries, TourTree.entries,
    expand, List.map_map, List.flatMap_map]
  apply List.flatMap_congr
  intro q hq
  simp [hT.copies q hq]

omit [MetricSpace α] in
/-- The state after the first request, a root with one copy, represents the initial state. -/
theorem UnitState.represents_initial [DecidableEq α] (x : α) :
    UnitState.Represents [x] ⟨TourTree.node ⟨x, 0, ⊤, none, true, 1⟩ [none], 1⟩
      (State.initial x) where
  wf := TourTree.wf_leaf _
  entries := rfl
  size := rfl
  copies := by simp

/-! ### One update -/

/-- `TreeNode.sideOf` computes the side rule of `Entry.child`. -/
theorem TreeNode.sideOf_val (c : TreeNode α) (x : α) : (c.sideOf x).val = match c.parent with
    | none => true
    | some (a, _) => if dist a c.point ≤ dist a x then c.right else !c.right := by
  unfold TreeNode.sideOf
  cases c.parent with
  | none => simp
  | some p => simp only [val_bind, val_query, val_test, val_ite, val_ret, val_op, decide_eq_true_eq]

/-- The entry of the new leaf, with the address of its parent followed by its code, is the entry
created by the formal algorithm. -/
theorem TreeNode.leaf_entry (c : TreeNode α) (addr : List OrderToken) (x : α) (age : ℕ) (k : ℤ) :
    (TreeNode.mk x age (k : WithTop ℤ) (some (c.point, c.age)) (c.sideOf x).val 1).entry
        (addr ++ [(TreeNode.mk x age (k : WithTop ℤ) (some (c.point, c.age))
          (c.sideOf x).val 1).code]) =
      (c.entry addr).child x age k := by
  classical
  simp only [TreeNode.entry, TreeNode.code, Entry.child, TreeNode.sideOf_val, WithTop.untopD_coe,
    branchKey]
  rcases hpar : c.parent with _ | ⟨a, i⟩
  · rfl
  · by_cases h : dist a c.point ≤ dist a x <;> simp [h]

/-- The update for a copy: one more copy at the node of age `a`. -/
theorem UnitState.update_val_of_found {lev : ℝ → ℤ} {T : UnitState α} {x : α} {a : ℕ}
    (h : (T.tree.scan lev x ⟨none, none⟩).val.found = some a) :
    (T.update lev x).val = ⟨(T.tree.bump a).val, T.size⟩ := by
  simp only [UnitState.update, val_bind, h, val_ret]

/-- The update for a new location: a new leaf below the node `c` of the best proposal `j`. -/
theorem UnitState.update_val_of_best {lev : ℝ → ℤ} {T : UnitState α} {x : α} {j : ℤ}
    {c : TreeNode α} (hf : (T.tree.scan lev x ⟨none, none⟩).val.found = none)
    (hb : (T.tree.scan lev x ⟨none, none⟩).val.best = some (j, c)) :
    (T.update lev x).val = ⟨(TourTree.attach c.age (TourTree.node
        ⟨x, T.size, ((j - 1 : ℤ) : WithTop ℤ), some (c.point, c.age), (c.sideOf x).val, 1⟩ [none])
        T.tree).val, T.size + 1⟩ := by
  simp only [UnitState.update, val_bind, hf, hb, val_op, val_ret]

omit [MetricSpace α] in
/-- Two lists of entries in the tour order with the same elements are equal. -/
theorem Entry.eq_of_pairwise_before {l₁ l₂ : List (Entry α)} (h₁ : l₁.Pairwise Entry.before)
    (h₂ : l₂.Pairwise Entry.before) (h : ∀ e, e ∈ l₁ ↔ e ∈ l₂) : l₁ = l₂ := by
  have : Std.Irrefl (Entry.before (α := α)) := ⟨fun e h => lt_irrefl e.key h⟩
  have : Std.Antisymm (Entry.before (α := α)) := ⟨fun _ _ h h' => (lt_asymm h h').elim⟩
  exact h₁.eq_of_mem_iff h₂ h

/-- **A repeated request.** If the scan finds a node at distance `0` from `x`, then `x` is the
location of that node, so that the state of the formal algorithm does not change, and the update
adds one copy to the run of that node, whose age is unique. -/
theorem UnitState.Represents.update_of_found [DecidableEq α] {lev : ℝ → ℤ} {xs : List α}
    {T : UnitState α} {s : State α} (hcore : onlineCore xs = some s) (hT : T.Represents xs s)
    {x : α} {a : ℕ} (hf : (T.tree.scan lev x ⟨none, none⟩).val.found = some a) :
    ¬ s.Fresh x ∧ (T.update lev x).val.Represents (xs ++ [x]) s := by
  obtain ⟨ds, hruns⟩ := onlineCore_runs hcore
  have hnodup : s.tour.Nodup := hruns.perm.nodup_iff.mpr hruns.nodup
  have hscan : (T.tree.scan lev x ⟨none, none⟩).val =
      scanList lev x ((T.tree.labeled []).map Prod.fst) ⟨none, none⟩ :=
    TourTree.scan_val lev x T.tree [] ⟨none, none⟩
  obtain ⟨n, hn, hna, hd⟩ := (scanList_found_some lev x _ ⟨none, none⟩ (hscan ▸ hf)).resolve_left
    (by simp)
  obtain ⟨⟨n', addr⟩, hq, rfl⟩ := List.mem_map.mp hn
  simp only at hna hd
  have hxn : x = n'.point := (dist_eq_zero.mp hd).symm
  have hen := hT.mem_entries hq
  refine ⟨fun hx => hx _ hen (by simp [hxn]), ?_⟩
  rw [UnitState.update_val_of_found hf]
  refine ⟨TourTree.wf_bump hT.wf a, ?_, hT.size, ?_⟩
  · rw [TourTree.entries, TourTree.bump_labeled, List.map_map, ← hT.entries]
    simp [Function.comp_def, TourTree.entries]
  · intro q' hq'
    rw [TourTree.bump_labeled] at hq'
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hq'
    have heq := hT.copies q hq
    have hqe := hT.mem_entries hq
    simp only [TreeNode.bumpIf_point]
    by_cases hqa : q.1.age = a
    · -- the node of age `a` is at `x`
      have he : q.1.entry q.2 = n'.entry addr :=
        hruns.ages_distinct _ hqe _ hen (by simp [hqa, hna])
      have hpt : q.1.point = x := by
        have := congrArg Entry.point he
        simp only [TreeNode.entry_point] at this
        rw [this, hxn]
      simp only [TreeNode.bumpIf, hqa, ↓reduceIte, heq, hpt, List.count_append,
        List.count_singleton_self]
    · -- every other node is elsewhere, since the locations of the nodes are distinct
      have hpt : q.1.point ≠ x := by
        intro hpt
        have he := List.inj_on_of_nodup_map hnodup hqe hen (by simp [hpt, hxn])
        exact hqa (by simpa [hna] using congrArg Entry.age he)
      simp [TreeNode.bumpIf, hqa, heq, List.count_append, Ne.symm hpt]

/-- **A new location.** If the scan finds no node at distance `0` from `x`, then `x` is a new
location. The root proposes a level, so that the scan finds a best proposal `(j, c)`; by
`State.select_eq_of_least`, `j` is the level and `c` the center chosen by Step 1, and the new leaf
describes the entry created by the formal algorithm (`TreeNode.leaf_entry`). After the leaf is
attached below `c`, the traversal lists the old entries and the new one; since it lists them in
the tour order, it lists the entries of the new formal state, in their order. -/
theorem UnitState.Represents.update_of_not_found [DecidableEq α] {lev : ℝ → ℤ}
    (hlev : IsLevelOracle lev) {xs : List α} {T : UnitState α} {s : State α}
    (hcore : onlineCore xs = some s) (hT : T.Represents xs s) {x : α}
    (hf : (T.tree.scan lev x ⟨none, none⟩).val.found = none) :
    ∃ hx : s.Fresh x, (T.update lev x).val.Represents (xs ++ [x]) (s.insert x hx) := by
  obtain ⟨ds, hruns⟩ := onlineCore_runs hcore
  set N := (T.tree.labeled []).map Prod.fst with hN
  have hscan : (T.tree.scan lev x ⟨none, none⟩).val = scanList lev x N ⟨none, none⟩ :=
    TourTree.scan_val lev x T.tree [] ⟨none, none⟩
  have hd : ∀ n ∈ N, dist n.point x ≠ 0 :=
    ((scanList_found_none lev x N ⟨none, none⟩).mp (hscan ▸ hf)).2
  have hx : s.Fresh x := by
    intro p hp hxp
    obtain ⟨q, hq, rfl⟩ := hT.exists_of_mem hp
    exact hd q.1 (List.mem_map_of_mem hq) (by rw [hxp, TreeNode.entry_point, dist_self])
  refine ⟨hx, ?_⟩
  -- the root proposes a level, so the scan finds a best proposal
  obtain ⟨qr, hqr, hqre⟩ := hT.exists_of_mem s.root_mem
  have hroot : proposedLevel lev x qr.1.point qr.1.birth = some (lev (dist qr.1.point x)) := by
    have hb : qr.1.birth = ⊤ := by
      have := congrArg Entry.birth hqre
      simpa [Entry.root] using this
    unfold proposedLevel
    rw [ite_eq_right (hd _ (List.mem_map_of_mem hqr)), hb, ite_eq_left le_top]
  obtain ⟨j, c, hbest, -⟩ :=
    scanList_best_min lev x N ⟨none, none⟩ (List.mem_map_of_mem hqr) hroot
  rw [← hscan] at hbest
  obtain ⟨hcN, hcj⟩ := (scanList_best_mem lev x N ⟨none, none⟩ (hscan ▸ hbest)).resolve_left
    (by simp)
  obtain ⟨⟨c', addr⟩, hcq, rfl⟩ := List.mem_map.mp hcN
  have hce := hT.mem_entries hcq
  -- Step 1 chooses the level `j` and the center `c'`
  have hsel : s.select x hx = ⟨j, c'.entry addr⟩ := by
    refine State.select_eq_of_least hlev hruns.ages_distinct hx hce hcj ?_
    intro p hp k hk
    obtain ⟨q, hq, rfl⟩ := hT.exists_of_mem hp
    obtain ⟨j', c'', h', hle⟩ :=
      scanList_best_min lev x N ⟨none, none⟩ (List.mem_map_of_mem hq) hk
    rw [← hscan, hbest] at h'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h')
    exact hle
  -- the new leaf describes the new entry
  set m : TreeNode α :=
    ⟨x, T.size, ((j - 1 : ℤ) : WithTop ℤ), some (c'.point, c'.age), (c'.sideOf x).val, 1⟩ with hm
  have hnew : m.entry (addr ++ [m.code]) = s.newEntry x hx := by
    rw [hm, TreeNode.leaf_entry, State.newEntry, hsel, hT.size]
  rw [UnitState.update_val_of_best hf hbest]
  have hwf := TourTree.wf_attach hT.wf c'.age (TourTree.wf_leaf m) m.code_ne_terminal []
    fun p hp => TreeNode.code_ne_of_age_ne (by
      have := hruns.hierarchy.2.1 _ (hT.mem_entries hp)
      simp only [TreeNode.entry_age] at this
      rw [hm, hT.size]
      exact this.ne)
  -- the nodes after attaching the leaf: the old ones and the new leaf
  have hmem := TourTree.mem_attach_leaf hT.wf ⟨c', hcq, rfl⟩ (fun p hp hpa => by
    have he : p.1.entry p.2 = c'.entry addr :=
      hruns.ages_distinct _ (hT.mem_entries hp) _ hce (by simp [hpa])
    simpa using congrArg Entry.address he) m
  refine ⟨hwf, ?_, ?_, ?_⟩
  · -- the traversal lists the entries of the new state, in the tour order
    apply Entry.eq_of_pairwise_before (hwf.entries_pairwise []) (hruns.next hx).ordered
    intro e
    rw [State.mem_insert, TourTree.entries, List.mem_map]
    constructor
    · rintro ⟨q, hq, rfl⟩
      rcases (hmem q).mp hq with hq | rfl
      · exact Or.inr (hT.mem_entries hq)
      · exact Or.inl hnew
    · rintro (rfl | he)
      · exact ⟨_, (hmem _).mpr (Or.inr rfl), hnew⟩
      · obtain ⟨q, hq, rfl⟩ := hT.exists_of_mem he
        exact ⟨q, (hmem q).mpr (Or.inl hq), rfl⟩
  · simp [hT.size, State.insert_length]
  · intro q hq
    have hxs : x ∉ xs := by
      intro h
      obtain ⟨p, hp, hpx⟩ := List.mem_map.mp (onlineCore_mem_tour hcore h)
      exact hx p hp hpx.symm
    rcases (hmem q).mp hq with hq | rfl
    · have hpt : q.1.point ≠ x := fun h => hx _ (hT.mem_entries hq) (by simp [h])
      simp [hT.copies q hq, List.count_append, Ne.symm hpt]
    · simp [hm, List.count_append, List.count_eq_zero_of_not_mem hxs]

/-- **One update.** If `T` represents the state `s` after the requests `xs`, then the update of `T`
for a request `x` represents the state of the formal algorithm after `xs ++ [x]`. -/
theorem UnitState.Represents.update [DecidableEq α] {lev : ℝ → ℤ} (hlev : IsLevelOracle lev)
    {xs : List α} {T : UnitState α} {s : State α} (hcore : onlineCore xs = some s)
    (hT : T.Represents xs s) (x : α) :
    ∃ s', onlineStep (some s) x = some s' ∧ (T.update lev x).val.Represents (xs ++ [x]) s' := by
  cases hf : (T.tree.scan lev x ⟨none, none⟩).val.found with
  | some a =>
    obtain ⟨hnf, hrep⟩ := hT.update_of_found hcore hf
    exact ⟨s, by simp [onlineStep, hnf], hrep⟩
  | none =>
    obtain ⟨hx, hrep⟩ := hT.update_of_not_found hlev hcore hf
    exact ⟨s.insert x hx, by simp [onlineStep, hx], hrep⟩

/-! ### The implementation computes `onlineTour` -/

/-- The optional state of the implementation tracks the optional state of the formal
algorithm. -/
def UnitState.Tracks [DecidableEq α] (xs : List α) : Option (UnitState α) → Option (State α) → Prop
  | none, none => True
  | some T, some s => T.Represents xs s
  | _, _ => False

/-- The implementation processes the requests one by one. -/
theorem unitRun_append (lev : ℝ → ℤ) (xs : List α) (x : α) :
    unitRun lev (xs ++ [x]) = (some (unitStep lev (unitRun lev xs).1 x).val.1,
      (unitStep lev (unitRun lev xs).1 x).val.2) := by
  simp [unitRun, List.foldl_append]

/-- **Correctness.** After every prefix of the requests, the state of the implementation
represents the state of the formal algorithm, and the implementation has listed `onlineTour`. -/
theorem unitRun_spec [DecidableEq α] {lev : ℝ → ℤ} (hlev : IsLevelOracle lev) (xs : List α) :
    UnitState.Tracks xs (unitRun lev xs).1 (onlineCore xs) ∧
      (unitRun lev xs).2 = onlineTour xs := by
  induction xs using List.reverseRecOn with
  | nil => exact ⟨trivial, rfl⟩
  | append_singleton xs x ih =>
    rw [unitRun_append, onlineCore_append]
    obtain ⟨htr, -⟩ := ih
    cases hT : (unitRun lev xs).1 with
    | none =>
      cases hc : onlineCore xs with
      | some s => rw [hT, hc] at htr; exact htr.elim
      | none =>
        obtain rfl := onlineCore_eq_none hc
        have hrep := UnitState.represents_initial (α := α) x
        refine ⟨hrep, ?_⟩
        simp only [unitStep, val_bind, val_op, val_ret]
        rw [hrep.write_eq, onlineTour]
        rfl
    | some T =>
      cases hc : onlineCore xs with
      | none => rw [hT, hc] at htr; exact htr.elim
      | some s =>
        rw [hT, hc] at htr
        obtain ⟨s', hs', hrep⟩ := htr.update hlev hc x
        refine ⟨?_, ?_⟩
        · simp only [unitStep, val_bind, val_ret, hs']
          exact hrep
        · simp only [unitStep, val_bind, val_ret]
          rw [hrep.write_eq, onlineTour, onlineCore_append, hc, hs']

/-- **The implementation computes the tour of the formal algorithm** for every input, with
repetitions allowed, and every correct level oracle. -/
theorem unitTour_eq [DecidableEq α] {lev : ℝ → ℤ} (hlev : IsLevelOracle lev) (xs : List α) :
    unitTour lev xs = onlineTour xs :=
  (unitRun_spec hlev xs).2

/-! ### Running time -/

/-- The shape of the state `T` of the implementation after `n` requests, whatever the answers of
the level oracle: the children lists are increasing (`TourTree.WF`), the traversal visits
`T.size ≤ n` nodes, with distinct ages below `T.size`, and the nodes store at most `n` copies in
total. -/
structure UnitState.Shape (n : ℕ) (T : UnitState α) : Prop where
  wf : T.tree.WF
  length_eq : (T.tree.labeled []).length = T.size
  age_lt : ∀ q ∈ T.tree.labeled [], q.1.age < T.size
  ages_nodup : ((T.tree.labeled []).map fun q => q.1.age).Nodup
  size_le : T.size ≤ n
  copies_le : ((T.tree.labeled []).map fun q => q.1.copies).sum ≤ n

omit [MetricSpace α] in
/-- A bound on the number of requests can be relaxed. -/
theorem UnitState.Shape.mono {n n' : ℕ} {T : UnitState α} (h : T.Shape n) (hn : n ≤ n') :
    T.Shape n' :=
  ⟨h.wf, h.length_eq, h.age_lt, h.ages_nodup, h.size_le.trans hn, h.copies_le.trans hn⟩

omit [MetricSpace α] in
/-- The state after the first request has the shape for one request. -/
theorem UnitState.shape_initial (x : α) :
    UnitState.Shape 1 ⟨TourTree.node ⟨x, 0, ⊤, none, true, 1⟩ [none], 1⟩ where
  wf := TourTree.wf_leaf _
  length_eq := by simp
  age_lt := by simp
  ages_nodup := by simp
  size_le := le_rfl
  copies_le := by simp

/-- If no node makes a proposal (impossible for a correct oracle, since the root proposes), the
update changes nothing. -/
theorem UnitState.update_val_of_none {lev : ℝ → ℤ} {T : UnitState α} {x : α}
    (hf : (T.tree.scan lev x ⟨none, none⟩).val.found = none)
    (hb : (T.tree.scan lev x ⟨none, none⟩).val.best = none) :
    (T.update lev x).val = T := by
  simp only [UnitState.update, val_bind, hf, hb, val_ret]

omit [MetricSpace α] in
private theorem sum_copies_bumpIf (a : ℕ) (l : List (TreeNode α × List OrderToken)) :
    ((l.map fun q => (q.1.bumpIf a, q.2)).map fun q => q.1.copies).sum =
      (l.map fun q => q.1.copies).sum + l.countP fun q => q.1.age = a := by
  induction l with
  | nil => simp
  | cons q l ih =>
    simp only [List.map_cons, List.sum_cons, List.countP_cons, ih]
    by_cases h : q.1.age = a
    · simp only [TreeNode.bumpIf, h, decide_true, ite_true]
      omega
    · simp only [TreeNode.bumpIf, h, decide_false, ite_false, Bool.false_eq_true]
      omega

omit [MetricSpace α] in
private theorem countP_age_le_one {l : List (TreeNode α × List OrderToken)}
    (h : (l.map fun q => q.1.age).Nodup) (a : ℕ) : l.countP (fun q => q.1.age = a) ≤ 1 := by
  induction l with
  | nil => simp
  | cons q l ih =>
    rw [List.map_cons, List.nodup_cons] at h
    rw [List.countP_cons]
    by_cases hq : q.1.age = a
    · have h0 : l.countP (fun q => q.1.age = a) = 0 :=
        List.countP_eq_zero.mpr fun p hp hpa =>
          h.1 (List.mem_map.mpr ⟨p, hp, (of_decide_eq_true hpa).trans hq.symm⟩)
      simp [hq, h0]
    · simpa [hq] using ih h.2

/-- **The shape is kept by every update**, whatever the answers of the level oracle. A copy adds
one copy at the node of its age, which is unique; a new node gets a fresh age and is attached
below a node of the tree, so that the traversal visits exactly one more node. -/
theorem UnitState.Shape.update {n : ℕ} {T : UnitState α} (hT : T.Shape n) (lev : ℝ → ℤ) (x : α) :
    (T.update lev x).val.Shape (n + 1) := by
  set r := (T.tree.scan lev x ⟨none, none⟩).val with hr
  set N := (T.tree.labeled []).map Prod.fst with hN
  have hscan : r = scanList lev x N ⟨none, none⟩ := TourTree.scan_val lev x T.tree [] ⟨none, none⟩
  cases hf : r.found with
  | some a =>
    rw [UnitState.update_val_of_found hf]
    refine ⟨TourTree.wf_bump hT.wf a, ?_, ?_, ?_, hT.size_le.trans (Nat.le_succ n), ?_⟩
    · rw [TourTree.bump_labeled, List.length_map, hT.length_eq]
    · intro q hq
      rw [TourTree.bump_labeled] at hq
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
      simpa using hT.age_lt p hp
    · rw [TourTree.bump_labeled, List.map_map]
      simpa [Function.comp_def] using hT.ages_nodup
    · rw [TourTree.bump_labeled, sum_copies_bumpIf]
      have := countP_age_le_one hT.ages_nodup a
      have := hT.copies_le
      omega
  | none =>
    cases hb : r.best with
    | none =>
      rw [UnitState.update_val_of_none hf hb]
      exact hT.mono (Nat.le_succ n)
    | some p =>
      obtain ⟨j, c⟩ := p
      rw [UnitState.update_val_of_best hf hb]
      obtain ⟨hcN, -⟩ :=
        (scanList_best_mem lev x N ⟨none, none⟩ (hscan ▸ hb)).resolve_left (by simp)
      obtain ⟨⟨c', addr⟩, hcq, rfl⟩ := List.mem_map.mp hcN
      set m : TreeNode α :=
        ⟨x, T.size, ((j - 1 : ℤ) : WithTop ℤ), some (c'.point, c'.age), (c'.sideOf x).val, 1⟩
        with hm
      have hwf := TourTree.wf_attach hT.wf c'.age (TourTree.wf_leaf m) m.code_ne_terminal []
        fun p hp => TreeNode.code_ne_of_age_ne (hT.age_lt p hp).ne
      have hmem := TourTree.mem_attach_leaf hT.wf ⟨c', hcq, rfl⟩ (fun p hp hpa =>
        congrArg Prod.snd (List.inj_on_of_nodup_map hT.ages_nodup hp hcq hpa)) m
      have hnew : (m, addr ++ [m.code]) ∉ T.tree.labeled [] :=
        fun h => lt_irrefl T.size (hT.age_lt _ h)
      have hperm : ((TourTree.attach c'.age (TourTree.node m [none]) T.tree).val.labeled []).Perm
          ((m, addr ++ [m.code]) :: T.tree.labeled []) :=
        (List.perm_ext_iff_of_nodup (hwf.labeled_nodup [])
          (List.nodup_cons.mpr ⟨hnew, hT.wf.labeled_nodup []⟩)).mpr fun q => by
            rw [hmem, List.mem_cons]
            exact or_comm
      refine ⟨hwf, ?_, ?_, ?_, Nat.succ_le_succ hT.size_le, ?_⟩
      · rw [hperm.length_eq, List.length_cons, hT.length_eq]
      · intro q hq
        rcases List.mem_cons.mp (hperm.subset hq) with rfl | hq
        · exact Nat.lt_succ_self _
        · exact (hT.age_lt q hq).trans (Nat.lt_succ_self _)
      · rw [(hperm.map _).nodup_iff, List.map_cons, List.nodup_cons]
        exact ⟨fun h => by
          obtain ⟨q, hq, hqa⟩ := List.mem_map.mp h
          have := hT.age_lt q hq
          rw [hqa] at this
          exact lt_irrefl T.size this, hT.ages_nodup⟩
      · rw [(hperm.map _).sum_eq, List.map_cons, List.sum_cons]
        have := hT.copies_le
        simp only [hm]
        omega

/-- After the requests `xs`, the state of the implementation has the shape for `xs.length`
requests, whatever the answers of the level oracle. -/
theorem unitRun_shape (lev : ℝ → ℤ) (xs : List α) {T : UnitState α}
    (h : (unitRun lev xs).1 = some T) : T.Shape xs.length := by
  induction xs using List.reverseRecOn generalizing T with
  | nil => simp [unitRun] at h
  | append_singleton xs x ih =>
    rw [unitRun_append] at h
    obtain rfl := Option.some.inj h
    cases hT : (unitRun lev xs).1 with
    | none =>
      simp only [unitStep, val_bind, val_op, val_ret]
      exact (UnitState.shape_initial x).mono (by simp)
    | some T₀ =>
      simp only [unitStep, val_bind, val_ret, List.length_append, List.length_singleton]
      exact (ih hT).update lev x

/-- The constant of the running time: the `t`-th request costs at most `58 t` operations. -/
def unitConstant : ℕ := 58

/-- **Running time.** The request `xs[i]`, the `(i + 1)`-st request, is processed with at most
`58 (i + 1)` unit operations, including the traversal that lists the new tour, whatever the
answers of the level oracle. Before the update, the tree has at most `i` nodes, hence size at most
`3i - 1`, and the update costs at most `18 (3i - 1) + 8` operations; after it, the tree has size
at most `3 (i + 1) - 1` and stores at most `i + 1` copies, which bounds the traversal. -/
theorem unitOps_le (lev : ℝ → ℤ) (xs : List α) (i : Fin xs.length) :
    unitOps lev xs i ≤ unitConstant * (i + 1) := by
  have hlen : (xs.take i).length = i := List.length_take_of_le i.isLt.le
  unfold unitOps unitConstant
  cases hT : (unitRun lev (xs.take i)).1 with
  | none =>
    have h := TourTree.write_ops (TourTree.node ⟨xs[i], 0, ⊤, none, true, 1⟩ [none]) [] []
    simp only [TourTree.labeled_leaf, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil] at h
    simp only [unitStep, ops_bind, ops_op, val_op, ops_ret, TourTree.size,
      TourTree.sizeItems] at h ⊢
    omega
  | some T =>
    have hS := unitRun_shape lev (xs.take i) hT
    rw [hlen] at hS
    have hS' := hS.update lev xs[i]
    have h₁ := hS.wf.size_le []
    have h₂ := hS'.wf.size_le []
    have hw := TourTree.write_ops (T.update lev xs[i]).val.tree [] []
    have hu := UnitState.update_ops lev T xs[i]
    have := hS.length_eq
    have := hS.size_le
    have := hS'.length_eq
    have := hS'.size_le
    have := hS'.copies_le
    simp only [unitStep, ops_bind, ops_ret]
    omega

/-- **Total running time.** The first `t` requests are processed with at most `58 t²` unit
operations, whatever the answers of the level oracle. -/
theorem unitWork_le (lev : ℝ → ℤ) (xs : List α) :
    unitWork lev xs ≤ unitConstant * xs.length ^ 2 := by
  unfold unitWork
  calc
    _ ≤ ∑ _i : Fin xs.length, unitConstant * xs.length :=
      Finset.sum_le_sum fun i _ => (unitOps_le lev xs i).trans
        (Nat.mul_le_mul_left _ (by omega))
    _ = _ := by simp [Finset.sum_const, Finset.card_univ]; ring

/-- One constant works for every metric space. The prefix function `A = onlineTour` of the
algorithm is implemented with children lists in tour order (`unitTour`), for every level oracle
`lev`, that is, every function that returns the level `j` with `r_{j-1} < d ≤ r_j` of a distance
`d > 0`; level oracles exist. In the unit-cost model, in which every distance query, comparison,
arithmetic operation, call of the level oracle, and visit or write of a list cell or a record
costs `1`, the `t`-th request is processed with at most `58 t` operations (`unitOps`, counted
along the code), and the first `t` requests with at most `58 t²` operations; these bounds hold
whatever the answers of the level oracle. -/
theorem deterministic_online_metric_tsp_unit_cost :
    ∃ C : ℝ, 0 < C ∧ ∀ (β : Type*) [MetricSpace β] [DecidableEq β],
      ∃ A : List β → List β,
        (∀ xs x, ∃ l r, A xs = l ++ r ∧ A (xs ++ [x]) = l ++ x :: r) ∧
        (∀ xs, List.Perm (A xs) xs) ∧
        (∀ xs t, List.Perm t xs → listCycleLength (A xs) ≤ C * listCycleLength t) ∧
        (∃ lev : ℝ → ℤ, IsLevelOracle lev) ∧
        (∀ lev : ℝ → ℤ, IsLevelOracle lev → ∀ xs, unitTour lev xs = A xs) ∧
        (∀ (lev : ℝ → ℤ) (xs : List β) (i : Fin xs.length), unitOps lev xs i ≤ 58 * (i + 1)) ∧
        (∀ (lev : ℝ → ℤ) (xs : List β), unitWork lev xs ≤ 58 * xs.length ^ 2) := by
  refine ⟨competitiveConstant, competitiveConstant_pos, fun β _ _ => ?_⟩
  exact ⟨onlineTour, onlineTour_legal, onlineTour_perm, fun _ _ ht => onlineTour_competitive ht,
    ⟨_, isLevelOracle_roundUp⟩, fun lev hlev xs => unitTour_eq hlev xs,
    fun lev xs i => unitOps_le lev xs i, fun lev xs => unitWork_le lev xs⟩

end DeterministicInsertion
