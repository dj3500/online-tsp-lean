module

public import DeterministicInsertion.Extensions.RoutingMap

/-! Relabeling or extending a recorded hierarchy preserves its grouped routing. -/

@[expose] public section

open scoped Classical

namespace DeterministicInsertion

namespace LevelTree

variable {V W X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

structure Hom (T : LevelTree V X) (U : LevelTree W Y) (f : V → W) : Prop where
  inj : Function.Injective f
  root : f T.root = U.root
  birth : ∀ p, U.birth (f p) = T.birth p
  parent : ∀ p, U.parent (f p) = f (T.parent p)
  key : ∀ p, U.key (f p) = T.key p
  distance : ∀ p q, dist (U.point (f p)) (U.point (f q)) = dist (T.point p) (T.point q)

variable {T : LevelTree V X} {U : LevelTree W Y} {f : V → W} (H : T.Hom U f)

include H

theorem Hom.at_iff (j : ℤ) (p : V) : U.At j (f p) ↔ T.At j p := by
  simp only [At, H.birth, ← H.root, H.inj.eq_iff]

theorem Hom.up (j : ℤ) (p : V) : U.up j (f p) = f (T.up j p) := by
  by_cases h : T.At (j+1) p
  · rw [U.up_self ((H.at_iff _ _).mpr h), T.up_self h]
  · rw [U.up_parent ((not_congr (H.at_iff _ _)).mpr h), T.up_parent h, H.parent]

theorem Hom.climb (j : ℤ) (n : ℕ) (p : V) :
    U.climb j n (f p) = f (T.climb j n p) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change U.up (j + n) (U.climb j n (f p)) = f (T.up (j + n) (T.climb j n p))
    rw [ih,H.up]

theorem Hom.ancestor (i j : ℤ) (p : V) :
    U.ancestor i j (f p) = f (T.ancestor i j p) := H.climb _ _ _

theorem Hom.grouped (base : ℤ) (g : ℕ) :
    (Extension.groupedRouting T base g).Hom (Extension.groupedRouting U base g) f := by
  refine ⟨H.inj,rfl,rfl,fun _ _ => H.ancestor ..,?_⟩
  intro i x
  dsimp only [Extension.groupedRouting]
  rw [H.ancestor]
  unfold Extension.preferredSlot Extension.signedDist
  simp only [H.key,H.distance]

end LevelTree

variable {α : Type*} [MetricSpace α]

structure State.Extends (s t : State α) : Prop where
  first : s.first = t.first
  records : ∀ e ∈ s.entries, e ∈ t.entries

omit [MetricSpace α] in
theorem State.Extends.refl (s : State α) : s.Extends s := ⟨rfl,fun _ h => h⟩

omit [MetricSpace α] in
theorem State.Extends.trans {s t u : State α} (h : s.Extends t) (h' : t.Extends u) : s.Extends u :=
  ⟨h.first.trans h'.first, fun e he => h'.records e (h.records e he)⟩

theorem State.insert_extends (s : State α) (x : α) (h : s.Fresh x) : s.Extends (s.insert x h) :=
  ⟨rfl, fun _ he => (State.mem_insert h).mpr (Or.inr he)⟩

def State.Extends.node {s t : State α} (h : s.Extends t) (p : s.Node) : t.Node :=
  ⟨p.val,State.mem_records.mpr (h.records _ (State.mem_records.mp p.2))⟩

omit [MetricSpace α] in
theorem State.Extends.node_inj {s t : State α} (h : s.Extends t) : Function.Injective h.node :=
  fun _ _ he => Subtype.ext (congrArg (fun p : t.Node => p.val) he)

omit [MetricSpace α] in
theorem State.Extends.root_eq {s t : State α} (h : s.Extends t) : h.node s.rootNode = t.rootNode :=
  Subtype.ext (congrArg Entry.root h.first)

theorem Runs.recordParent_extends {s t : State α} {xs ys : List α}
    (hs : Runs xs s) (ht : Runs ys t) (h : s.Extends t) (p : s.Node) :
    ht.recordParent (h.node p) = h.node (hs.recordParent p) := by
  by_cases hp : p = s.rootNode
  · subst p
    rw [h.root_eq, Runs.recordParent, dite_eq_right (not_not_intro rfl),
      Runs.recordParent, dite_eq_right (not_not_intro rfl), h.root_eq]
  · have hp' : h.node p ≠ t.rootNode := fun he =>
      hp (h.node_inj (he.trans h.root_eq.symm))
    have hs' := congrArg Entry.parent (hs.record_edge hp).1
    have ht' := congrArg Entry.parent (ht.record_edge hp').1
    change p.val.parent = some ((hs.recordParent p).val.point,(hs.recordParent p).val.age) at hs'
    change p.val.parent = some ((ht.recordParent (h.node p)).val.point,(ht.recordParent (h.node p)).val.age) at ht'
    have he := (congrArg Prod.snd (Option.some.inj (ht'.symm.trans hs')))
    exact Subtype.ext (ht.ages_distinct _ (State.mem_records.mp (ht.recordParent (h.node p)).2) _
      (State.mem_records.mp (h.node (hs.recordParent p)).2) he)

noncomputable def Runs.identityTree {s : State α} {xs : List α} (h : Runs xs s) : LevelTree s.Node α :=
  h.levelTree (fun p => p.val.point) (fun _ _ => rfl)

theorem Runs.identityTree_extends {s t : State α} {xs ys : List α}
    (hs : Runs xs s) (ht : Runs ys t) (h : s.Extends t) :
    hs.identityTree.Hom ht.identityTree h.node :=
  ⟨h.node_inj,h.root_eq,fun _ => rfl,fun p => hs.recordParent_extends ht h p,fun _ => rfl,fun _ _ => rfl⟩

theorem Runs.levelTree_view {s : State α} {xs : List α} (h : Runs xs s)
    {Y : Type*} [PseudoMetricSpace Y] (view : s.Node → Y)
    (hd : ∀ p q, dist (view p) (view q) = dist p.val.point q.val.point) :
    h.identityTree.Hom (h.levelTree view hd) id :=
  ⟨fun _ _ h => h,rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl,hd⟩

end DeterministicInsertion
