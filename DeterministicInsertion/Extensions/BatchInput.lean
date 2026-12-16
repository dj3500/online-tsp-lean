module

public import DeterministicInsertion.Extensions.OneBatch
public import DeterministicInsertion.Extensions.GuideExtension
public import DeterministicInsertion.Extensions.BatchDepth

/-! From arrivals to leaf copies, including repeated occurrences of a location. -/

@[expose] public section

open Finset
open scoped Classical

namespace DeterministicInsertion.Extension

variable {V Y : Type*} [PseudoMetricSpace Y]

noncomputable def bottomRepresentative (T : LevelTree V Y) (base : ℤ) (p : V) : V :=
  T.ancestor (min (T.birth p) base) base p

theorem bottomRepresentative_at (T : LevelTree V Y) (base : ℤ) (p : V) :
    T.At base (bottomRepresentative T base p) :=
  T.ancestor_at (min_le_right _ _) (Or.inr (min_le_left _ _))

theorem bottomRepresentative_close (T : LevelTree V Y) (base : ℤ) (p : V) :
    dist (T.point p) (T.point (bottomRepresentative T base p)) ≤ 3 * scale base :=
  T.ancestor_dist (min_le_right _ _) (Or.inr (min_le_left _ _))

noncomputable def arrivalCopies (T : LevelTree V Y) (base : ℤ) (arrivals : List V) : List (CopyId V) :=
  (arrivals.zipIdx).map fun a => ⟨bottomRepresentative T base a.1, a.2⟩

theorem arrivalCopies_length (T : LevelTree V Y) (base : ℤ) (arrivals : List V) :
    (arrivalCopies T base arrivals).length = arrivals.length := by simp [arrivalCopies]

theorem arrivalCopies_nodup (T : LevelTree V Y) (base : ℤ) (arrivals : List V) :
    (arrivalCopies T base arrivals).Nodup := by
  have he : (arrivalCopies T base arrivals).map CopyId.serial = List.range arrivals.length := by
    rw [arrivalCopies, List.map_map]
    change (arrivals.zipIdx 0).map Prod.snd = _
    rw [List.zipIdx_map_snd,List.range_eq_range']
  have hn : ((arrivalCopies T base arrivals).map CopyId.serial).Nodup := by
    rw [he]
    exact List.nodup_range
  exact hn.of_map _

theorem arrivalCopies_at (T : LevelTree V Y) (base : ℤ) (arrivals : List V)
    {x : CopyId V} (hx : x ∈ arrivalCopies T base arrivals) : T.At base x.node := by
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
  exact bottomRepresentative_at T base a.1

theorem arrivalCopies_origin (T : LevelTree V Y) (base : ℤ) (arrivals : List V)
    {x : CopyId V} (hx : x ∈ arrivalCopies T base arrivals) :
    ∃ p, arrivals[x.serial]? = some p ∧ x.node = bottomRepresentative T base p := by
  obtain ⟨⟨p,i⟩,hp,rfl⟩ := List.mem_map.mp hx
  obtain ⟨_,hi,he⟩ := List.mem_zipIdx hp
  simp only [zero_add,Nat.sub_zero] at hi he
  refine ⟨p,?_ ,rfl⟩
  change arrivals[i]? = some p
  rw [List.getElem?_eq_getElem hi, ← he]

theorem arrivalCopies_prefix (T : LevelTree V Y) (base : ℤ) {l r : List V} (h : l <+: r) :
    arrivalCopies T base l <+: arrivalCopies T base r := by
  obtain ⟨s,rfl⟩ := h
  rw [arrivalCopies,arrivalCopies,List.zipIdx_append,List.map_append]
  exact List.prefix_append _ _

variable {W X : Type*} [PseudoMetricSpace X]

theorem arrivalCopies_map {T : LevelTree V Y} {U : LevelTree W X} {f : V → W} (H : T.Hom U f)
    (base : ℤ) (xs : List V) :
    arrivalCopies U base (xs.map f) = (arrivalCopies T base xs).map (CopyId.map f) := by
  unfold arrivalCopies
  rw [List.zipIdx_map,List.map_map,List.map_map]
  apply List.map_congr_left
  intro a _
  apply CopyId.same
  · change U.ancestor (min (U.birth (f a.1)) base) base (f a.1) =
      f (T.ancestor (min (T.birth a.1) base) base a.1)
    rw [H.birth,H.ancestor]
  · rfl

noncomputable def batchCells (T : LevelTree V Y) (base : ℤ) (g h : ℕ) (xs : List V) :
    List (CopyId V × Option ℕ) :=
  (groupedRouting T base g).cells 0 h (arrivalCopies T base xs)

theorem batchCells_extend {T : LevelTree V Y} {U : LevelTree W X} {f : V → W} (H : T.Hom U f)
    (base : ℤ) (g h : ℕ) {l : List V} {r : List W} (hp : l.map f <+: r) :
    (batchCells T base g h l).map (Routing.mapCell f) <+: batchCells U base g h r := by
  unfold batchCells
  rw [← (H.grouped base g).cells_map, ← arrivalCopies_map H]
  exact (groupedRouting U base g).cells_prefix 0 h (arrivalCopies_prefix U base hp)

end DeterministicInsertion.Extension
