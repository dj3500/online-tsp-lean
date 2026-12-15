module

public import DeterministicInsertion.MistakeMarks
public import DeterministicInsertion.MarkOrder

/-! Assemble the witnesses for one selected mistake at each of a finite set of parents. -/

@[expose] public section

open Set Finset
open scoped BigOperators Classical

namespace DeterministicInsertion

variable {V β : Type*} [PseudoMetricSpace β]

structure SelectedMarks (F : TourFrame β) (T : LevelTree V β) where
  chosen : Finset V
  level : chosen → ℤ
  oriented : ∀ p : chosen, Oriented F T p (level p)
  witness : ∀ p : chosen, MistakeMark F T p (level p)

namespace SelectedMarks

variable {F : TourFrame β} {T : LevelTree V β} (D : SelectedMarks F T)

abbrev Mark := (↥D.chosen) × Fin 3

def parentMark (p : D.chosen) : D.Mark := (p, 0)
def pivotMark (p : D.chosen) : D.Mark := (p, 1)
def childMark (p : D.chosen) : D.Mark := (p, 2)

noncomputable def site (m : D.Mark) : V :=
  if m.2 = 0 then T.parent m.1 else if m.2 = 1 then m.1 else (D.witness m.1).child

noncomputable def label (m : D.Mark) : β := T.point (D.site m)

noncomputable def time (m : D.Mark) : ℝ :=
  let w := D.witness m.1
  readTime w.reverse (if m.2 = 0 then w.a else if m.2 = 1 then w.m else w.x)

def stage (m : D.Mark) : ℤ :=
  if m.2 = 2 then D.level m.1 - 1 else T.birth m.1

noncomputable def key (m : D.Mark) : ℝ ×ₗ (ℕ ×ₗ ℕ) :=
  toLex (D.time m, toLex (T.age m.1, m.2.val))

noncomputable def displacement (m : D.Mark) : ℝ := dist (F.walk (D.time m)) (D.label m)

noncomputable def totalDisplacement : ℝ := ∑ m : D.Mark, D.displacement m

noncomputable def weight : ℝ := ∑ p : D.chosen, scale (D.level p)

noncomputable def all : List D.Mark := (Finset.univ : Finset D.Mark).toList

noncomputable def phase (j : ℤ) := atStage D.label D.key D.stage D.all j

noncomputable def final := replay D.label D.key PolygonState.empty (byStage D.stage D.all)

@[simp] theorem label_parent (p : D.chosen) : D.label (D.parentMark p) = T.point (T.parent p) := by
  simp [label, site, parentMark]

@[simp] theorem label_pivot (p : D.chosen) : D.label (D.pivotMark p) = T.point p := by
  simp [label, site, pivotMark]

@[simp] theorem label_child (p : D.chosen) : D.label (D.childMark p) = T.point (D.witness p).child := by
  simp [label, site, childMark]

@[simp] theorem time_parent (p : D.chosen) :
    D.time (D.parentMark p) = readTime (D.witness p).reverse (D.witness p).a := by simp [time, parentMark]

@[simp] theorem time_pivot (p : D.chosen) :
    D.time (D.pivotMark p) = readTime (D.witness p).reverse (D.witness p).m := by simp [time, pivotMark]

@[simp] theorem time_child (p : D.chosen) :
    D.time (D.childMark p) = readTime (D.witness p).reverse (D.witness p).x := by simp [time, childMark]

@[simp] theorem stage_parent (p : D.chosen) : D.stage (D.parentMark p) = T.birth p := by
  simp [stage, parentMark]

@[simp] theorem stage_pivot (p : D.chosen) : D.stage (D.pivotMark p) = T.birth p := by
  simp [stage, pivotMark]

@[simp] theorem stage_child (p : D.chosen) : D.stage (D.childMark p) = D.level p - 1 := by
  simp [stage, childMark]

@[simp] theorem displacement_parent (p : D.chosen) : D.displacement (D.parentMark p) = 0 := by
  simpa only [displacement, time_parent, label_parent, TourFrame.readWalk, dist_self] using
    congrArg (fun z => dist z (T.point (T.parent p))) (D.witness p).a_exact

theorem displacement_pivot (p : D.chosen) :
    D.displacement (D.pivotMark p) ≤ 4 * (ε * scale (D.level p)) := by
  simpa only [displacement, time_pivot, label_pivot, TourFrame.readWalk] using (D.witness p).m_near

theorem displacement_child (p : D.chosen) :
    D.displacement (D.childMark p) ≤ 4 * (ε * scale (D.level p)) := by
  simpa only [displacement, time_child, label_child, TourFrame.readWalk] using (D.witness p).x_near

theorem time_inside (m : D.Mark) : D.time m ∈ Icc 0 F.length := by
  obtain ⟨p, i⟩ := m
  fin_cases i
  · exact (D.witness p).a_inside
  · exact (D.witness p).m_inside
  · exact (D.witness p).x_inside

theorem site_at_stage (m : D.Mark) : T.At (D.stage m) (D.site m) := by
  obtain ⟨p, i⟩ := m
  fin_cases i
  · exact (T.edge p (D.oriented p).1).2.1.imp_right (fun h => (by omega : T.birth p ≤ T.birth p + 1).trans h)
  · exact Or.inr le_rfl
  · exact Or.inr (D.witness p).child_birth.ge

theorem total_displacement_le : D.totalDisplacement ≤ 8 * ε * D.weight := by
  rw [totalDisplacement, Fintype.sum_prod_type, weight, mul_sum]
  refine sum_le_sum fun p _ => ?_
  rw [Fin.sum_univ_three]
  change D.displacement (D.parentMark p) + D.displacement (D.pivotMark p) + D.displacement (D.childMark p) ≤ _
  rw [D.displacement_parent]
  linarith [D.displacement_pivot p, D.displacement_child p]

theorem time_mono {m n : D.Mark} (h : D.key m ≤ D.key n) : D.time m ≤ D.time n := by
  rcases h.eq_or_lt with he | hl
  · exact (congrArg (fun x => (ofLex x).1) he).le
  · rcases Prod.Lex.lt_iff.mp hl with hl | ⟨he, _⟩
    · exact hl.le
    · exact he.le

theorem at_time_ordered (j : ℤ) : (D.phase j).tour.Pairwise (fun a b => D.time a ≤ D.time b) :=
  (replay_ordered (lab := D.label) (key := D.key) PolygonState.empty
    (stagePrefix D.stage D.all j) List.Pairwise.nil).imp fun h => D.time_mono h

theorem final_time_ordered : D.final.tour.Pairwise (fun a b => D.time a ≤ D.time b) :=
  (replay_ordered (lab := D.label) (key := D.key) PolygonState.empty
    (byStage D.stage D.all) List.Pairwise.nil).imp fun h => D.time_mono h

theorem all_nodup : D.all.Nodup := Finset.nodup_toList _

@[simp] theorem mem_all (p : D.Mark) : p ∈ D.all := by simp [all]

theorem at_mem {j : ℤ} {p : D.Mark} : p ∈ (D.phase j).tour ↔ j ≤ D.stage p := by
  simp only [phase, atStage_mem, mem_all, true_and]

theorem trace_to_stage (j : ℤ) : LedgerTrace D.label PolygonState.empty (D.phase j) :=
  atStage_trace D.all_nodup j

theorem trace_stage_to_final (j : ℤ) : LedgerTrace D.label (D.phase j) D.final :=
  atStage_final D.all_nodup j

theorem trace_final : LedgerTrace D.label PolygonState.empty D.final :=
  replay_trace _ _ (by simp [PolygonState.empty])
    ((byStage_perm D.stage D.all).nodup_iff.mpr D.all_nodup) (by simp [PolygonState.empty])

theorem at_trace {j k : ℤ} (h : k ≤ j) : LedgerTrace D.label (D.phase j) (D.phase k) :=
  atStage_later D.all_nodup h

theorem at_healthy (j : ℤ) : Healthy D.label (D.phase j).tour (D.phase j).credit :=
  (D.trace_to_stage j).healthy (empty_healthy D.label) (fun _ => le_rfl)

theorem at_credit_nonneg (j : ℤ) (p : β) : 0 ≤ (D.phase j).credit p :=
  (D.trace_to_stage j).credit_le p

theorem final_length_le : listCycleLength (D.final.tour.map D.label) ≤
    F.length + 2 * D.totalDisplacement := by
  let l := D.final.tour.map fun m => (D.time m, D.label m)
  have hs : (l.map Prod.fst).Pairwise (· ≤ ·) := by
    simp only [l, List.map_map, List.pairwise_map, Function.comp_apply]
    exact D.final_time_ordered
  have h := marked_polygon_length F.nonneg F.closed F.speed l (by
    intro p hp
    obtain ⟨m, _, rfl⟩ := List.mem_map.mp hp
    exact D.time_inside m) hs
  have hperm : D.final.tour.Perm D.all :=
    (replay_perm _ _).trans (by simpa only [PolygonState.empty, List.append_nil] using byStage_perm D.stage D.all)
  have hd : (D.final.tour.map D.displacement).sum = D.totalDisplacement := by
    rw [(hperm.map D.displacement).sum_eq]
    exact Finset.sum_map_toList _ _
  have hlab : Prod.snd ∘ (fun m : D.Mark => (D.time m, D.label m)) = D.label := rfl
  have hdisp : (fun m : ℝ × β => dist m.2 (F.walk m.1)) ∘
      (fun m : D.Mark => (D.time m, D.label m)) = D.displacement := by
    funext _
    exact dist_comm _ _
  simpa only [l, List.map_map, hlab, hdisp, hd] using h

def interval (p : D.chosen) (big : Bool) : Set ℝ :=
  let w := D.witness p
  if big then uIcc w.a w.m else uIcc w.m w.x

def height (p : D.chosen) (big : Bool) : ℤ := if big then T.birth p else D.level p

def inInterval (p : D.chosen) (big : Bool) (m : D.Mark) : Prop :=
  readTime (D.witness p).reverse (D.time m) ∈ D.interval p big

def flagged (p : D.chosen) : Prop :=
  ∃ (big : Bool) (m : D.Mark), D.inInterval p big m ∧ scale (D.height p big) / 20 < D.displacement m

theorem interval_big_iff {p : D.chosen} {m : D.Mark} :
    D.inInterval p true m ↔ D.time m ∈ uIcc (D.time (D.parentMark p)) (D.time (D.pivotMark p)) := by
  simp only [inInterval, interval, ite_true, readTime_mem_uIcc, time_parent, time_pivot]

theorem interval_small_iff {p : D.chosen} {m : D.Mark} :
    D.inInterval p false m ↔ D.time m ∈ uIcc (D.time (D.pivotMark p)) (D.time (D.childMark p)) := by
  simp only [inInterval, interval, Bool.false_eq_true, ite_false, readTime_mem_uIcc, time_pivot, time_child]

theorem interval_close {p : D.chosen} {big : Bool} {m : D.Mark} (h : D.inInterval p big m) :
    dist (T.point p) (F.walk (D.time m)) ≤ 8 * scale (D.height p big) := by
  cases big
  · simpa only [TourFrame.readWalk, readTime_readTime, height, Bool.false_eq_true, ite_false] using
      (D.witness p).small_close _ h
  · simpa only [TourFrame.readWalk, readTime_readTime, height, ite_true] using
      (D.witness p).big_close _ h

theorem height_oriented (p : D.chosen) (big : Bool) : Oriented F T p (D.height p big) := by
  cases big
  · exact D.oriented p
  · exact Oriented.up_at_site F T (D.oriented p) (D.oriented p).2.1 le_rfl

theorem height_ge_level (p : D.chosen) (big : Bool) : D.level p ≤ D.height p big := by
  cases big
  · exact le_rfl
  · exact (D.oriented p).2.1

end SelectedMarks

end DeterministicInsertion
