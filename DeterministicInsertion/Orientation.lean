module

public import DeterministicInsertion.LevelTree
public import DeterministicInsertion.Offline

/-! Orientation is chosen once at birth and matched down the regular run. -/

@[expose] public section

open Set
open scoped Classical

namespace DeterministicInsertion

variable {V β : Type*} [PseudoMetricSpace β]

structure TourFrame (β : Type*) [PseudoMetricSpace β] where
  walk : ℝ → β
  length : ℝ
  sites : Set β
  nonneg : 0 ≤ length
  continuous : Continuous walk
  closed : walk 0 = walk length
  speed : ∀ a ∈ Icc 0 length, ∀ b ∈ Icc 0 length, dist (walk a) (walk b) ≤ |a - b|
  visited : sites ⊆ walk '' Icc 0 length

noncomputable def OfflineTour.frame {α : Type*} [PseudoMetricSpace α] {S : Finset α}
    (P : OfflineTour S) : TourFrame (S → ℝ) :=
  ⟨P.walk, P.length, P.sites, P.length_nonneg, P.continuous, P.closed,
    fun a _ b _ => P.distance_le_time a b, P.sites_in_walk⟩

variable (F : TourFrame β)

def TourFrame.domain (p : β) (j : ℤ) := tourBall F.walk F.length p (256 * scale j)

theorem TourFrame.in_domain {p x : β} {j : ℤ}
    (hx : x ∈ F.walk '' Icc 0 F.length) (hd : dist p x ≤ 256 * scale j) :
    x ∈ F.domain p j :=
  ⟨hx, show dist x p ≤ 256 * scale j by rwa [dist_comm]⟩

theorem TourFrame.center_in_domain {p : β} (hp : p ∈ F.sites) (j : ℤ) :
    p ∈ F.domain p j := F.in_domain (F.visited hp) (by linarith [scale_pos j, dist_self p])

def TourFrame.Regular (p : β) (j : ℤ) : Prop :=
  ∃ f, RegularAt F.walk F.length F.sites p (scale j) f

noncomputable def TourFrame.base (p : β) (j : ℤ) : β → ℝ :=
  if h : F.Regular p j then Classical.choose h else fun _ => 0

theorem TourFrame.base_regular {p : β} {j : ℤ} (h : F.Regular p j) :
    RegularAt F.walk F.length F.sites p (scale j) (F.base p j) := by
  rw [TourFrame.base, dite_eq_left h]
  exact Classical.choose_spec h

theorem TourFrame.radius_exists {p : β} (hp : p ∈ F.sites) {r : ℝ}
    (hr : 0 ≤ r) (hf : r ≤ dist p (F.walk 0)) :
    ∃ x ∈ F.walk '' Icc 0 F.length, dist p x = r := by
  obtain ⟨m, hm, he⟩ := F.visited hp
  let d := fun t => dist p (F.walk t)
  have hd : Continuous d := continuous_const.dist F.continuous
  have hm₀ : d m = 0 := by simp [d, he]
  obtain ⟨u, hu, heq⟩ := intermediate_value_Icc' hm.1 hd.continuousOn ⟨hm₀.symm ▸ hr, hf⟩
  exact ⟨F.walk u, ⟨u, ⟨hu.1, hu.2.trans hm.2⟩, rfl⟩, heq⟩

noncomputable def TourFrame.witness (p : β) (j : ℤ) : β :=
  if h : ∃ x ∈ F.walk '' Icc 0 F.length, dist p x = scale j then Classical.choose h else p

theorem TourFrame.witness_spec {p : β} {j : ℤ} (hp : p ∈ F.sites) (h : scale j ≤ dist p (F.walk 0)) :
    F.witness p j ∈ F.walk '' Icc 0 F.length ∧ dist p (F.witness p j) = scale j := by
  have he := F.radius_exists hp (scale_pos j).le h
  rw [TourFrame.witness, dite_eq_left he]
  exact Classical.choose_spec he

noncomputable def orientTo (f : β → ℝ) (a b : β) (pos : Prop) : β → ℝ :=
  if (f a < f b ↔ pos) then f else fun x => -f x

omit [PseudoMetricSpace β] in
theorem orientTo_order {f : β → ℝ} {a b : β} (h : f a ≠ f b) (pos : Prop) :
    orientTo f a b pos a < orientTo f a b pos b ↔ pos := by
  unfold DeterministicInsertion.orientTo
  split
  · assumption
  · rename_i hnot
    change -f a < -f b ↔ pos
    rw [neg_lt_neg_iff, ← not_le, le_iff_lt_or_eq]
    simp only [h, or_false]
    tauto

theorem RegularAt.orientTo {γ : ℝ → β} {L R : ℝ} {S : Set β} {p a b : β} {f : β → ℝ}
    (hf : RegularAt γ L S p R f) (pos : Prop) :
    RegularAt γ L S p R (orientTo f a b pos) := by
  unfold DeterministicInsertion.orientTo
  split
  · exact hf
  · exact hf.reflect

def AgreeOn (f g : β → ℝ) (S : Set β) (d : ℝ) : Prop :=
  ∀ ⦃x y⦄, x ∈ S → y ∈ S → d < dist x y → (f x < f y ↔ g x < g y)

theorem AgreeOn.reflect {f g : β → ℝ} {S : Set β} {d : ℝ} (h : AgreeOn f g S d) :
    AgreeOn (fun x => -f x) (fun x => -g x) S d := by
  intro x y hx hy hd
  simpa only [neg_lt_neg_iff] using h hy hx (by rwa [dist_comm])

theorem ChartOn.match_by_pair {f g : β → ℝ} {U S : Set β} {e : ℝ} {a b : β}
    (hf : ChartOn f U e) (hg : ChartOn g S e) (he : 0 ≤ e)
    (ha : a ∈ U ∩ S) (hb : b ∈ U ∩ S) (hd : 10 * e < dist a b) :
    AgreeOn f (orientTo g a b (f a < f b)) (U ∩ S) (30 * e) := by
  have hg' : ChartOn (orientTo g a b (f a < f b)) S e := by
    unfold orientTo
    split
    · exact hg
    · exact hg.reflect
  have hord := (orientTo_order (hg.distinguishes ha.2 hb.2 (by linarith)) (f a < f b)).symm
  intro x y hx hy hxy
  exact hf.agree_of_agree hg' ha hb hx hy he hd hord hxy

variable (T : LevelTree V β)

noncomputable def orientationDown (p : V) : ℕ → β → ℝ
  | 0 => orientTo (F.base (T.point p) (T.birth p)) (T.point (T.parent p)) (T.point p) (T.right p = true)
  | n + 1 =>
    let j := T.birth p - (n + 1 : ℕ)
    let w := F.witness (T.point p) j
    orientTo (F.base (T.point p) j) (T.point p) w (orientationDown p n (T.point p) < orientationDown p n w)

noncomputable def nodeChart (p : V) (j : ℤ) : β → ℝ :=
  orientationDown F T p (T.birth p - j).toNat

def Oriented (p : V) (j : ℤ) : Prop :=
  p ≠ T.root ∧ j ≤ T.birth p ∧ ∀ k ∈ Icc j (T.birth p), F.Regular (T.point p) k

theorem Oriented.level {p : V} {j : ℤ} (h : Oriented F T p j) : T.At j p := Or.inr h.2.1

theorem Oriented.up_at_site {p : V} {j k : ℤ} (h : Oriented F T p j)
    (hjk : j ≤ k) (hk : k ≤ T.birth p) : Oriented F T p k :=
  ⟨h.1, hk, fun i hi => h.2.2 i ⟨hjk.trans hi.1, hi.2⟩⟩

theorem orientationDown_regular {p : V} {n : ℕ} (h : F.Regular (T.point p) (T.birth p - n)) :
    RegularAt F.walk F.length F.sites (T.point p) (scale (T.birth p - n))
      (orientationDown F T p n) := by
  cases n with
  | zero =>
    simp only [Nat.cast_zero, sub_zero, orientationDown] at h ⊢
    exact (F.base_regular h).orientTo _
  | succ n => exact (F.base_regular h).orientTo _

theorem nodeChart_regular {p : V} {j : ℤ} (h : F.Regular (T.point p) j) (hj : j ≤ T.birth p) :
    RegularAt F.walk F.length F.sites (T.point p) (scale j) (nodeChart F T p j) := by
  have he : T.birth p - ↑(T.birth p - j).toNat = j := by omega
  simpa only [nodeChart, he] using (orientationDown_regular F T
    (p := p) (n := (T.birth p - j).toNat) (he.symm ▸ h))

theorem Oriented.chart {p : V} {j : ℤ} (h : Oriented F T p j) :
    RegularAt F.walk F.length F.sites (T.point p) (scale j) (nodeChart F T p j) :=
  nodeChart_regular F T (h.2.2 j ⟨le_rfl, h.2.1⟩) h.2.1

theorem birth_chart_order {p : V} (h : Oriented F T p (T.birth p))
    (hpoint : ∀ x, T.point x ∈ F.sites) :
    nodeChart F T p (T.birth p) (T.point (T.parent p)) < nodeChart F T p (T.birth p) (T.point p) ↔
      T.right p = true := by
  have hb := F.base_regular (h.2.2 _ ⟨le_rfl, le_rfl⟩)
  have he := (T.edge p h.1).2.2
  have h₀ := scale_pos (T.birth p)
  have hh := scale_succ (T.birth p)
  have hm := F.in_domain (F.visited (hpoint (T.parent p))) (j := T.birth p)
    (by rw [dist_comm]; linarith [he.2.1])
  have hne := hb.chart.distinguishes hm (F.center_in_domain (hpoint p) _)
    (by have hε : ε * scale (T.birth p) = scale (T.birth p) / 100000000 := by unfold ε; ring
        linarith [he.1])
  simpa only [nodeChart, sub_self, Int.toNat_zero, orientationDown] using
    orientTo_order hne (T.right p = true)

theorem nodeChart_matches {p : V} {j : ℤ} (h : Oriented F T p j) (hj : j + 1 ≤ T.birth p)
    (hp : T.point p ∈ F.sites) :
    AgreeOn (nodeChart F T p (j + 1)) (nodeChart F T p j)
      (F.domain (T.point p) (j + 1) ∩ F.domain (T.point p) j) (30 * (ε * scale (j + 1))) := by
  let n := (T.birth p - (j + 1)).toNat
  have hn : (T.birth p - j).toNat = n + 1 := by dsimp [n]; omega
  have hnj : T.birth p - ↑(n + 1) = j := by dsimp [n]; omega
  have h₀ := h.chart
  have h₁ := (Oriented.up_at_site F T h (by omega) hj).chart
  have hs := scale_succ j
  have hr := scale_pos j
  have hw := F.witness_spec hp (j := j) (by linarith [h₁.start_far])
  have hw₀ := F.in_domain (j := j) hw.1 (by linarith [hw.2])
  have hw₁ := F.in_domain (j := j + 1) hw.1 (by linarith [hw.2])
  have he₀ : ε * scale j ≤ ε * scale (j + 1) :=
    mul_le_mul_of_nonneg_left (scale_strictMono.monotone (by omega)) ε_pos.le
  have he₁ : 10 * (ε * scale (j + 1)) < dist (T.point p) (F.witness (T.point p) j) := by
    rw [hw.2]
    have hε : ε * scale (j + 1) = scale (j + 1) / 100000000 := by unfold ε; ring
    linarith
  have hmatch := ChartOn.match_by_pair h₁.chart ((F.base_regular
    (h.2.2 j ⟨le_rfl, h.2.1⟩)).chart.weaken he₀) (mul_nonneg ε_pos.le (scale_pos _).le)
    ⟨F.center_in_domain hp _, F.center_in_domain hp _⟩ ⟨hw₁, hw₀⟩ he₁
  have heq : nodeChart F T p j =
      orientTo (F.base (T.point p) j) (T.point p) (F.witness (T.point p) j)
        (nodeChart F T p (j + 1) (T.point p) <
          nodeChart F T p (j + 1) (F.witness (T.point p) j)) := by
    unfold nodeChart
    rw [hn, orientationDown, hnj]
  rwa [heq]

def CorrectChildren (p : V) (j : ℤ) : Prop :=
  ∀ x, x ≠ p → T.At (j - 1) x → T.up (j - 1) x = p →
    (nodeChart F T p j (T.point p) < nodeChart F T p j (T.point x) ↔ T.right x = true)

def Good (p : V) (j : ℤ) : Prop := Oriented F T p j ∧ CorrectChildren F T p j

def Mistaken (p : V) (j : ℤ) : Prop := Oriented F T p j ∧ ¬ CorrectChildren F T p j

end DeterministicInsertion
