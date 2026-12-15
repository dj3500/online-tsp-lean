module

public import DeterministicInsertion.Hierarchy
public import DeterministicInsertion.Charts

/-! The finite tree data consumed by the geometric analysis. -/

@[expose] public section

namespace DeterministicInsertion

open scoped Classical

structure LevelTree (V β : Type*) [PseudoMetricSpace β] where
  root : V
  point : V → β
  birth : V → ℤ
  parent : V → V
  age : V → ℕ
  right : V → Bool
  address : V → List OrderToken
  age_inj : Function.Injective age
  address_inj : Function.Injective address
  edge : ∀ p, p ≠ root →
    let a := parent p
    let h := birth p
    age a < age p ∧ (a = root ∨ h + 1 ≤ birth a) ∧
      scale h < dist (point a) (point p) ∧ dist (point a) (point p) ≤ scale (h + 1) ∧
      address p = address a ++ branchKey (right p) h (age p)
  priority : ∀ p, p ≠ root → ∀ u, age u < age (parent p) →
    (u = root ∨ birth p + 1 ≤ birth u) → scale (birth p + 1) < dist (point u) (point p)
  sign : ∀ p, p ≠ root →
    right p = if parent p = root then true else
      if dist (point (parent (parent p))) (point (parent p)) ≤ dist (point (parent (parent p))) (point p)
      then right (parent p) else !(right (parent p))
  separated : ∀ j p q, p ≠ q → (p = root ∨ j ≤ birth p) → (q = root ∨ j ≤ birth q) →
    scale j < dist (point p) (point q)
  tokens : ∀ j p, (p = root ∨ j ≤ birth p) → ∀ t ∈ address p,
    ∃ b k i, j ≤ k ∧ t = branchToken b k i

namespace LevelTree

variable {V β : Type*} [PseudoMetricSpace β] (T : LevelTree V β)

def At (j : ℤ) (p : V) : Prop := p = T.root ∨ j ≤ T.birth p

theorem at_root (j : ℤ) : T.At j T.root := Or.inl rfl

theorem At.of_le {T : LevelTree V β} {j k : ℤ} {p : V} (h : T.At k p) (hjk : j ≤ k) : T.At j p :=
  h.imp_right hjk.trans

def key (p : V) : List OrderToken := T.address p ++ [terminalToken]

theorem key_inj : Function.Injective T.key := fun _ _ he =>
  T.address_inj (List.append_cancel_right he)

theorem point_inj : Function.Injective T.point := by
  intro p q he
  by_contra hn
  have hl := T.separated (min (T.birth p) (T.birth q)) p q hn
    (Or.inr (min_le_left _ _)) (Or.inr (min_le_right _ _))
  rw [he, dist_self] at hl
  exact (not_lt_of_ge (scale_pos _).le) hl

noncomputable def up (j : ℤ) (p : V) : V := by
  classical
  exact if T.At (j + 1) p then p else T.parent p

theorem up_self {j : ℤ} {p : V} (h : T.At (j + 1) p) : T.up j p = p := by
  classical
  exact ite_eq_left h

theorem up_parent {j : ℤ} {p : V} (h : ¬ T.At (j + 1) p) : T.up j p = T.parent p := by
  classical
  exact ite_eq_right h

theorem newborn {j : ℤ} {p : V} (h : T.At j p) (hn : ¬ T.At (j + 1) p) :
    p ≠ T.root ∧ T.birth p = j := by
  have hr : p ≠ T.root := fun he => hn (Or.inl he)
  have hl := h.resolve_left hr
  have hh : ¬ j + 1 ≤ T.birth p := fun he => hn (Or.inr he)
  exact ⟨hr, by omega⟩

theorem nonself_child {j : ℤ} {p x : V} (hne : x ≠ p) (hx : T.At (j - 1) x)
    (hup : T.up (j - 1) x = p) : x ≠ T.root ∧ T.parent x = p ∧ T.birth x = j - 1 := by
  have hn : ¬ T.At (j - 1 + 1) x := fun h => hne ((T.up_self h).symm.trans hup)
  have hh := T.newborn hx hn
  exact ⟨hh.1, (T.up_parent hn).symm.trans hup, hh.2⟩

theorem child_birth_bounds {j : ℤ} {p x : V} (hx : x ≠ T.root) (hp : T.parent x = p)
    (hb : T.birth x = j - 1) :
    scale (j - 1) < dist (T.point p) (T.point x) ∧ dist (T.point p) (T.point x) ≤ scale j := by
  have h := (T.edge x hx).2.2
  have hl := h.1
  have hh := h.2.1
  rw [hp, hb] at hl hh
  rw [sub_add_cancel] at hh
  exact ⟨hl, hh⟩

theorem up_at {j : ℤ} {p : V} (h : T.At j p) : T.At (j + 1) (T.up j p) := by
  by_cases hn : T.At (j + 1) p
  · rwa [T.up_self hn]
  · obtain ⟨hr, hj⟩ := T.newborn h hn
    rw [T.up_parent hn, ← hj]
    exact (T.edge p hr).2.1

theorem up_dist {j : ℤ} {p : V} (h : T.At j p) :
    dist (T.point (T.up j p)) (T.point p) ≤ scale (j + 1) := by
  by_cases hn : T.At (j + 1) p
  · rw [T.up_self hn, dist_self]
    exact (scale_pos _).le
  · obtain ⟨hr, hj⟩ := T.newborn h hn
    rw [T.up_parent hn, ← hj]
    exact (T.edge p hr).2.2.2.1

theorem up_priority {j : ℤ} {p u : V} (hp : T.At j p) (hu : T.At (j + 1) u)
    (h : T.age u < T.age (T.up j p)) : scale (j + 1) < dist (T.point u) (T.point p) := by
  by_cases hn : T.At (j + 1) p
  · rw [T.up_self hn] at h
    exact T.separated (j + 1) u p (fun he => (lt_irrefl _ (he ▸ h))) hu hn
  · obtain ⟨hr, hj⟩ := T.newborn hp hn
    rw [T.up_parent hn] at h
    rw [← hj] at hu ⊢
    exact T.priority p hr u h hu

theorem up_extension {j : ℤ} {p : V} (hp : T.At j p) :
    ∃ d u, NearToken j d ∧ T.key p = T.address (T.up j p) ++ d :: u := by
  by_cases hn : T.At (j + 1) p
  · exact ⟨terminalToken, [], Or.inl rfl, by rw [T.up_self hn]; rfl⟩
  · obtain ⟨hr, hk⟩ := T.newborn hp hn
    refine ⟨branchToken (T.right p) j (T.age p), [terminalToken], Or.inr ⟨_, _, rfl⟩, ?_⟩
    rw [T.up_parent hn]
    unfold key
    rw [(T.edge p hr).2.2.2.2, hk, List.append_assoc]
    rfl

theorem up_lt_lifts {j : ℤ} {p q : V} (hp : T.At j p) (hq : T.At j q)
    (h : T.key (T.up j p) < T.key (T.up j q)) : T.key p < T.key q := by
  obtain ⟨d, u, hd, he⟩ := T.up_extension hp
  obtain ⟨c, v, hc, hf⟩ := T.up_extension hq
  have htokens {x : V} (hx : T.At (j + 1) x) (t : OrderToken) (ht : t ∈ T.address x) : OldToken j t := by
    obtain ⟨b, k, i, hk, he⟩ := T.tokens (j + 1) x hx t ht
    exact ⟨b, k, i, by omega, he⟩
  rw [he, hf]
  exact compare_through_level (htokens (T.up_at hp)) (htokens (T.up_at hq)) h hd hc u v

theorem up_mono {j : ℤ} {p q : V} (hp : T.At j p) (hq : T.At j q)
    (h : T.key p ≤ T.key q) : T.key (T.up j p) ≤ T.key (T.up j q) :=
  le_of_not_gt fun ht => (not_lt_of_ge h) (T.up_lt_lifts hq hp ht)

theorem up_chart_mono {j : ℤ} {p q : V} {f : β → ℝ} {S : Set β} {e : ℝ} (hf : ChartOn f S e)
    (he : 3 * e < scale j) (hp : T.At j p) (hq : T.At j q)
    (hpm : T.point p ∈ S) (hqm : T.point q ∈ S)
    (hppm : T.point (T.up j p) ∈ S) (hqqm : T.point (T.up j q) ∈ S)
    (h : f (T.point p) ≤ f (T.point q)) : f (T.point (T.up j p)) ≤ f (T.point (T.up j q)) := by
  by_contra! hlt
  have hup : T.up j q ≠ T.up j p := fun he => (lt_irrefl _ (he ▸ hlt))
  have hsep := T.separated (j + 1) _ _ hup (T.up_at hq) (T.up_at hp)
  have hpq : q ≠ p := fun he => hup (congrArg (T.up j) he)
  have hqsep := T.separated j _ _ hpq hq hp
  have he' : 3 * e < scale (j + 1) := he.trans (scale_strictMono (by omega))
  have hn : T.age (T.up j q) ≠ T.age (T.up j p) := fun he => hup (T.age_inj he)
  rcases hn.lt_or_gt with h₁ | h₂
  · exact (not_lt_of_ge h) (hf.parent_mono hqqm hppm hqm hpm he' he hlt hsep hqsep
      (T.up_dist hq) (T.up_dist hp) (Or.inl (T.up_priority hp (T.up_at hq) h₁)))
  · exact (not_lt_of_ge h) (hf.parent_mono hqqm hppm hqm hpm he' he hlt hsep hqsep
      (T.up_dist hq) (T.up_dist hp) (Or.inr (T.up_priority hq (T.up_at hp) h₂)))

noncomputable def climb (j : ℤ) : ℕ → V → V
  | 0, p => p
  | n + 1, p => T.up (j + n) (climb j n p)

theorem climb_at {j : ℤ} {p : V} (h : T.At j p) (n : ℕ) : T.At (j + n) (T.climb j n p) := by
  induction n with
  | zero => simpa [climb] using h
  | succ n ih =>
    simpa only [climb, Nat.cast_succ, add_assoc] using T.up_at ih

theorem climb_self {j : ℤ} {p : V} (n : ℕ) (h : T.At (j + n) p) : T.climb j n p = p := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h₀ := h.of_le (show j + (n : ℤ) ≤ j + (↑(n + 1) : ℤ) by omega)
    rw [climb, ih h₀, T.up_self (by simpa only [Nat.cast_succ, add_assoc] using h)]

theorem climb_mono {j : ℤ} {p q : V} (hp : T.At j p) (hq : T.At j q)
    (h : T.key p ≤ T.key q) (n : ℕ) : T.key (T.climb j n p) ≤ T.key (T.climb j n q) := by
  induction n with
  | zero => exact h
  | succ n ih => exact T.up_mono (T.climb_at hp n) (T.climb_at hq n) ih

theorem climb_lt_lifts {j : ℤ} {p q : V} (hp : T.At j p) (hq : T.At j q) (n : ℕ)
    (h : T.key (T.climb j n p) < T.key (T.climb j n q)) : T.key p < T.key q := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih (T.up_lt_lifts (T.climb_at hp n) (T.climb_at hq n) h)

theorem climb_dist {j : ℤ} {p : V} (hp : T.At j p) (n : ℕ) :
    dist (T.point p) (T.point (T.climb j n p)) ≤ 3 * (scale (j + n) - scale j) := by
  induction n with
  | zero => simp [climb]
  | succ n ih =>
    have hu := T.up_dist (T.climb_at hp n)
    have hs := scale_succ (j + n)
    have ht := dist_triangle (T.point p) (T.point (T.climb j n p)) (T.point (T.up (j + n) (T.climb j n p)))
    rw [dist_comm (T.point (T.climb j n p))] at ht
    simp only [climb, Nat.cast_succ, ← add_assoc]
    linarith

theorem climb_add (j : ℤ) (n m : ℕ) (p : V) :
    T.climb (j + n) m (T.climb j n p) = T.climb j (n + m) p := by
  induction m with
  | zero => simp [climb]
  | succ m ih =>
    simp only [climb, ih]
    change T.up (j + n + m) (T.climb j (n + m) p) =
      T.up (j + (↑(n + m) : ℤ)) (T.climb j (n + m) p)
    rw [Nat.cast_add, add_assoc]

end LevelTree

end DeterministicInsertion
