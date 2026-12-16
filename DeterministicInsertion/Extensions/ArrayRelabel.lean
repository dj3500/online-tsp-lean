module

public import DeterministicInsertion.Extensions.ArrayExecutable
public import DeterministicInsertion.Equivariance

/-! Relabeling a request prefix preserves its occupied cell numbers. -/

@[expose] public section

open scoped Classical

namespace DeterministicInsertion.Extension

variable {α β : Type*}

def Layout.relabel (f : α → β) (l : Layout α) : Layout β := l.map (Prod.map id f)

def StreamState.relabel (f : α → β) (a : StreamState α) : StreamState β :=
  ⟨a.initial, a.sealed.relabel f, a.active.relabel f, a.batches⟩

theorem Layout.relabel_shift (f : α → β) (n : ℕ) (l : Layout α) :
    (l.shift n).relabel f = (l.relabel f).shift n := by
  simp only [Layout.shift, relabel, List.map_map]; rfl

theorem StreamState.relabel_layout (f : α → β) (g s : ℕ) (a : StreamState α) :
    (a.relabel f).layout g s = (a.layout g s).relabel f := by
  simp only [layout, relabel, baseAddress, Layout.relabel, List.map_append, Layout.shift, List.map_map]
  rfl

theorem StreamState.relabel_step (f : α → β) (g s : ℕ) (a : StreamState α)
    (l : Batch → Layout α) (r : Batch → Layout β) (x : α) (j : Option ℤ)
    (h : ∀ b, r b = (l b).relabel f) :
    (a.relabel f).step g s r (f x) j = (a.step g s l x j).relabel f := by
  have hl (b : Batch) : (a.relabel f).launch g s b (r b) = (a.launch g s b (l b)).relabel f := by
    simp only [launch, relabel_layout, h]; rfl
  have hg (b : Batch) (rest : List Batch) :
      (a.relabel f).grow b rest (r b) = (a.grow b rest (l b)).relabel f := by rw [h]; rfl
  cases j with
  | none => simp [step, stepWith, zeroStep, relabel, Layout.relabel, List.map_append]
  | some j =>
    simp only [step_some]
    change (match a.batches with | [] => _ | _ :: _ => _) = _
    cases a.batches with
    | nil => exact hl _
    | cons b rest =>
      simp only
      by_cases hj : b.level = j <;> by_cases hu : b.used < b.capacity s <;>
        simp only [ite_true, ite_false, hj, hu, hl, hg]

variable [MetricSpace α] [MetricSpace β] [DecidableEq α] [DecidableEq β]
variable {f : α → β} {xs : List α}

def Snapshot.relabelNode (P : Snapshot xs) (Q : Snapshot (xs.map f))
    (h : Q.state = P.state.map f) (p : P.state.Node) : Q.state.Node :=
  ⟨p.val.map f, State.mem_records.mpr (h ▸ List.mem_map_of_mem (State.mem_records.mp p.2))⟩

omit [DecidableEq α] [DecidableEq β] in
theorem Snapshot.relabelHom (P : Snapshot xs) (Q : Snapshot (xs.map f))
    (h : Q.state = P.state.map f) (hf : ∀ a ∈ xs, ∀ b ∈ xs, dist (f a) (f b) = dist a b) :
    P.tree.Hom Q.tree (P.relabelNode Q h) := by
  let F := P.relabelNode Q h
  refine ⟨fun a b he => P.tree.age_inj (congrArg (fun p : Q.state.Node => p.val.age) he),
    ?_, fun _ => rfl, ?_, fun _ => rfl, ?_⟩
  · apply Subtype.ext
    exact congrArg (fun p => Entry.root p.first) (h.symm : P.state.map f = Q.state)
  · intro p
    apply Q.tree.age_inj
    change (Q.tree.parent (F p)).val.age = (P.tree.parent p).val.age
    rw [← Q.parentAge_eq, ← P.parentAge_eq]
    change parentAge (p.val.map f) = parentAge p.val
    cases he : p.val.parent <;> simp [parentAge, Entry.map, he]
  · intro p q
    exact hf _ (P.points.mp (List.mem_map_of_mem (State.mem_records.mp p.2))) _
      (P.points.mp (List.mem_map_of_mem (State.mem_records.mp q.2)))

def relabelRequest (f : α → β) {xs : List α} (x : {a : α // a ∈ xs}) :
    {b : β // b ∈ xs.map f} := ⟨f x.val, List.mem_map_of_mem x.2⟩

noncomputable local instance {γ : Type*} (s : State γ) : DecidableEq s.Node := Classical.decEq _

omit [DecidableEq α] [DecidableEq β] in
theorem Snapshot.occupied_relabel (P : Snapshot xs) (Q : Snapshot (xs.map f))
    (hf : ∀ a ∈ xs, ∀ b ∈ xs, dist (f a) (f b) = dist a b)
    (g N : ℕ) (j : ℤ) (batch : List P.Request) :
    Q.occupied g N j (batch.map (relabelRequest f)) = (P.occupied g N j batch).relabel f := by
  have h : Q.state = P.state.map f := Option.some.inj
    (Q.core.symm.trans ((onlineCore_map hf).trans (congrArg (Option.map (State.map f)) P.core)))
  let F := P.relabelNode Q h
  have H : P.tree.Hom Q.tree F := P.relabelHom Q h hf
  have hs : (batch.map (relabelRequest f)).map Q.site = (batch.map P.site).map F := by
    simp only [List.map_map]
    apply List.map_congr_left
    intro x _
    apply Q.tree.point_inj
    rw [Function.comp_apply, Q.site_point]
    change f x.val = f (P.tree.point (P.site x))
    rw [P.site_point]
  let k := batchDepth g N
  let base := j - (g : ℤ) * k
  simp only [occupied,batchPlacements,hs]
  change ((groupedRouting Q.tree base g).positions (arrivalCopies Q.tree base
    ((batch.map P.site).map F)) k Q.tree.root).filterMap _ =
      Layout.relabel f (((groupedRouting P.tree base g).positions
        (arrivalCopies P.tree base (batch.map P.site)) k P.tree.root).filterMap _)
  rw [← H.root, arrivalCopies_map H, (H.grouped base g).positions_map, List.filterMap_map,
    Layout.relabel, List.map_filterMap]
  refine List.filterMap_congr fun a _ => ?_
  change ((batch.map (relabelRequest f))[a.1.serial]?).map (fun x => (a.2,x.val)) = _
  rw [List.getElem?_map]
  cases batch[a.1.serial]? <;> rfl

omit [MetricSpace α] [MetricSpace β] [DecidableEq α] [DecidableEq β] in
theorem suffixSites_relabel (f : α → β) (xs : List α) (m : ℕ) :
    suffixSites (xs.map f) m = (suffixSites xs m).map (relabelRequest f) := by
  apply (List.map_injective_iff.mpr Subtype.val_injective)
  rw [suffixSites_values, List.map_map, ← show f ∘ Subtype.val =
    Subtype.val ∘ relabelRequest f from rfl, ← List.map_map, suffixSites_values]
  simp [suffix]

theorem rebuildBatch_relabel (g s : ℕ) (b : Batch)
    (hf : ∀ a ∈ xs, ∀ c ∈ xs, dist (f a) (f c) = dist a c) :
    rebuildBatch g s (xs.map f) b = (rebuildBatch g s xs b).relabel f := by
  by_cases hn : xs = []
  · subst xs
    rfl
  · have hm : xs.map f ≠ [] := fun he => hn (List.map_eq_nil_iff.mp he)
    rw [rebuildBatch, dite_eq_left hm, rebuildBatch, dite_eq_left hn, suffixSites_relabel]
    exact Snapshot.occupied_relabel _ _ hf _ _ _ _

theorem guideBand_relabel (hf : ∀ a ∈ xs, ∀ b ∈ xs, dist (f a) (f b) = dist a b) :
    guideBand (xs.map f) = guideBand xs := by
  rw [guideBand, guideBand, guideLength, guideLength, onlineTour_map hf]
  rw [listCycleLength_map_isometricOn f (onlineTour xs)]
  exact fun a ha b hb => hf a ((onlineTour_perm xs).mem_iff.mp ha) b ((onlineTour_perm xs).mem_iff.mp hb)

theorem arrayState_relabel (q n : ℕ) (hf : ∀ a ∈ xs, ∀ b ∈ xs, dist (f a) (f b) = dist a b) :
    arrayState q n (xs.map f) = (arrayState q n xs).relabel f := by
  induction xs using List.reverseRecOn with
  | nil => simp only [List.map_nil, arrayState, List.reverseRecOn_nil]; rfl
  | append_singleton ys x ih =>
    rw [List.map_append, List.map_singleton, arrayState_snoc, arrayState_snoc, ih
      (fun a ha b hb => hf a (List.mem_append_left _ ha) b (List.mem_append_left _ hb))]
    rw [← List.map_singleton, ← List.map_append, guideBand_relabel hf]
    exact StreamState.relabel_step _ _ _ _ _ _ _ _ (fun b => rebuildBatch_relabel _ _ b hf)

theorem arrayLayout_relabel (q n : ℕ)
    (hf : ∀ a ∈ xs, ∀ b ∈ xs, dist (f a) (f b) = dist a b) :
    arrayLayout q n (xs.map f) = (arrayLayout q n xs).relabel f := by
  unfold arrayLayout
  split
  · simp only [arrivalLayout, List.zipIdx_map, Layout.relabel, List.map_map]; rfl
  · rw [arrayState_relabel q n hf, StreamState.relabel_layout]

end DeterministicInsertion.Extension
