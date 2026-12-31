module

public import GameTheoryLib.Examples.NormalForm.PowerControl
public import GameTheoryLib.ExtensiveForm.MovesInOrder
public import Mathlib.Algebra.Order.Rearrangement
public import Mathlib.Algebra.BigOperators.Fin

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Power control with an order of moves

This continues the example `PowerControl`: `K` transmitters share one channel, and each one wants
many successful transmissions per unit of power. Now they choose their powers one after the other,
and each one sees the powers of the users before. For example, the first one is a primary user, and
the others have a cognitive radio.

A user who moves early knows that a higher power makes all later users louder. So this user chooses
a lower power, and everybody gains.

- There is exactly one subgame-perfect equilibrium, with an explicit formula
  (`isOrderedEquilibrium_iff`, `received_eq`).
- Each user gets at least as much as in the game in which all move at the same time
  (`efficiency_nash_le`).
- Later users have an advantage over earlier users (`effectiveness_mono`).
- For the sum of all payoffs, the user with the smallest product of rate and channel gain should
  move first (`welfare_perm_le`).

The file `PowerHierarchyOutage` has numbers for a special success rate, for which there is always an
equilibrium.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), §7.5.
-/

namespace GameTheoryLib.Examples.PowerControl

public section

open Finset
open scoped NNReal

/-! ### The best ratio of a user with followers -/

/-- The efficiency at the ratio `x`, if the later users answer with the load `b`. This load says how
much of the received power of the user comes back as the power of the later users. -/
@[expose]
noncomputable def loadedEfficiency (f : ℝ → ℝ) (b x : ℝ) : ℝ :=
  f x * (1 - b * x) / x

/-- The ratio `γ` is the only best one under the load `b`. All possible ratios satisfy
`b * x < 1`.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), §7.5.1,
where the ratio is the solution of `x (1 - b x) f' x = f x`. -/
structure IsTarget (f : ℝ → ℝ) (b γ : ℝ) : Prop where
  /-- The ratio is positive. -/
  pos : 0 < γ
  /-- The ratio is possible. -/
  mul_lt_one : b * γ < 1
  /-- All other possible ratios are worse. -/
  lt_of_ne : ∀ x, 0 ≤ x → b * x < 1 → x ≠ γ → loadedEfficiency f b x < loadedEfficiency f b γ

/-- The best ratio without later users is the peak of `PowerControl`. -/
theorem IsPeak.isTarget {f : ℝ → ℝ} {β : ℝ} (hf : IsPeak f β) : IsTarget f 0 β := by
  refine ⟨hf.pos, by simp, fun x hx _ hne => ?_⟩
  simp only [loadedEfficiency, zero_mul, sub_zero, mul_one]
  rcases hne.lt_or_gt with h | h
  · exact hf.strictMonoOn ⟨hx, h.le⟩ ⟨hf.pos.le, le_rfl⟩ h
  · exact hf.lt_of_gt x h

/-- The value of the best ratio is positive. -/
theorem IsTarget.value_pos {f : ℝ → ℝ} {b γ : ℝ} (h : IsTarget f b γ) :
    0 < loadedEfficiency f b γ := by
  simpa [loadedEfficiency] using h.lt_of_ne 0 le_rfl (by simp) h.pos.ne

private theorem loadedEfficiency_eq (f : ℝ → ℝ) (b x : ℝ) :
    loadedEfficiency f b x = f x / x * (1 - b * x) := by
  rw [loadedEfficiency]
  ring

/-- With a higher load, the best ratio is lower, and also the efficiency `f x / x`. -/
theorem IsTarget.mono {f : ℝ → ℝ} {b b' γ γ' : ℝ} (h : IsTarget f b γ) (h' : IsTarget f b' γ')
    (hb' : 0 ≤ b') (hb : b' ≤ b) : γ ≤ γ' ∧ f γ / γ ≤ f γ' / γ' := by
  have hγ := h.pos
  have hγ' := h'.pos
  have hg : 0 < f γ / γ := by
    have := h.value_pos
    rw [loadedEfficiency_eq] at this
    exact pos_of_mul_pos_left this (by linarith [h.mul_lt_one])
  have hle : γ ≤ γ' := by
    by_contra! hlt
    have h1 : b' * γ < 1 := (mul_le_mul_of_nonneg_right hb hγ.le).trans_lt h.mul_lt_one
    have h2 : b * γ' < 1 :=
      (mul_le_mul_of_nonneg_left hlt.le (hb'.trans hb)).trans_lt h.mul_lt_one
    have e1 := h.lt_of_ne γ' hγ'.le h2 hlt.ne
    have e2 := h'.lt_of_ne γ hγ.le h1 hlt.ne'
    rw [loadedEfficiency_eq, loadedEfficiency_eq] at e1 e2
    have h3 := h.mul_lt_one
    have h4 := h'.mul_lt_one
    -- Multiply the two inequalities. The load `b` makes the higher ratio less attractive.
    have e3 : f γ' / γ' * ((1 - b * γ') * (1 - b' * γ)) <
        f γ' / γ' * ((1 - b * γ) * (1 - b' * γ')) := by
      have a1 := mul_lt_mul_of_pos_right e1 (sub_pos.2 h1)
      have a2 := mul_lt_mul_of_pos_right e2 (sub_pos.2 h3)
      linarith
    have hg' : 0 < f γ' / γ' := by
      have := h'.value_pos
      rw [loadedEfficiency_eq] at this
      exact pos_of_mul_pos_left this (by linarith)
    have := lt_of_mul_lt_mul_left e3 hg'.le
    nlinarith [mul_nonneg (sub_nonneg.2 hb) (sub_nonneg.2 hlt.le)]
  refine ⟨hle, ?_⟩
  have h1 : b' * γ < 1 := (mul_le_mul_of_nonneg_left hle hb').trans_lt h'.mul_lt_one
  have e : loadedEfficiency f b' γ ≤ loadedEfficiency f b' γ' := by
    rcases eq_or_ne γ γ' with rfl | hne
    · exact le_rfl
    · exact (h'.lt_of_ne γ hγ.le h1 hne).le
  rw [loadedEfficiency_eq, loadedEfficiency_eq] at e
  have h2 : 1 - b' * γ' ≤ 1 - b' * γ := by linarith [mul_le_mul_of_nonneg_left hle hb']
  refine le_of_mul_le_mul_right ?_ (sub_pos.2 h'.mul_lt_one)
  exact (mul_le_mul_of_nonneg_left h2 hg.le).trans e

/-! ### The plan of all users -/

variable {K : ℕ}

/-- The part of the total power at the receiver that comes from user `i`, if the ratio of this user
is `γ i`. -/
@[expose]
noncomputable def powerShare (γ : Fin K → ℝ) (i : Fin K) : ℝ :=
  γ i / (1 + γ i)

/-- The part of the total power that does not come from the users `k, k + 1, …`. -/
@[expose]
noncomputable def restShare (γ : Fin K → ℝ) (k : ℕ) : ℝ :=
  1 - ∑ j : Fin K with k ≤ j.val, powerShare γ j

/-- The load that user `i` gets from the later users. -/
@[expose]
noncomputable def load (γ : Fin K → ℝ) (i : Fin K) : ℝ :=
  1 / restShare γ (i.val + 1) - 1

/-- Each user has the best ratio, for the load of the users after this one.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), equation
(7.15). -/
@[expose]
def IsPlan (f : ℝ → ℝ) (γ : Fin K → ℝ) : Prop :=
  ∀ i, IsTarget f (load γ i) (γ i)

private theorem restShare_last (γ : Fin K → ℝ) : restShare γ K = 1 := by
  rw [restShare, filter_false_of_mem fun j _ => not_le.2 j.2, sum_empty, sub_zero]

private theorem restShare_succ (γ : Fin K → ℝ) (i : Fin K) :
    restShare γ i = restShare γ (i.val + 1) - powerShare γ i := by
  have : (univ.filter fun j : Fin K => i.val ≤ j.val) =
      insert i (univ.filter fun j : Fin K => i.val + 1 ≤ j.val) := by
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
    omega
  rw [restShare, restShare, this, sum_insert (by simp)]
  ring

namespace IsPlan

variable {f : ℝ → ℝ} {γ : Fin K → ℝ}

theorem powerShare_pos (h : IsPlan f γ) (i : Fin K) : 0 < powerShare γ i :=
  div_pos (h i).pos (by linarith [(h i).pos])

/-- The users never use the total power completely, so there is room for the noise. -/
theorem restShare_pos (h : IsPlan f γ) {k : ℕ} (hk : k ≤ K) : 0 < restShare γ k := by
  induction hk using Nat.decreasingInduction with
  | self => simp [restShare_last]
  | of_succ k hk ih =>
    have h1 := (h ⟨k, hk⟩).mul_lt_one
    have h2 := (h ⟨k, hk⟩).pos
    have h3 := restShare_succ γ ⟨k, hk⟩
    simp only [load, powerShare] at h1 h3
    rw [h3, sub_pos, div_lt_iff₀ (by linarith)]
    have h4 : γ ⟨k, hk⟩ / restShare γ (k + 1) < 1 + γ ⟨k, hk⟩ := by
      rw [div_eq_mul_one_div]
      linarith
    rw [div_lt_iff₀ ih] at h4
    linarith

theorem restShare_le_one (h : IsPlan f γ) (k : ℕ) : restShare γ k ≤ 1 :=
  sub_le_self _ (sum_nonneg fun j _ => (h.powerShare_pos j).le)

theorem restShare_mono (h : IsPlan f γ) : Monotone (restShare γ) := fun _ _ hkl =>
  sub_le_sub_left (sum_le_sum_of_subset_of_nonneg
    (monotone_filter_right _ fun _ _ hj => hkl.trans hj) fun j _ _ => (h.powerShare_pos j).le) _

theorem load_nonneg (h : IsPlan f γ) (i : Fin K) : 0 ≤ load γ i :=
  sub_nonneg.2 ((one_le_div (h.restShare_pos i.2)).2 (h.restShare_le_one _))

/-- A later user has a lower load. -/
theorem load_anti (h : IsPlan f γ) {i j : Fin K} (hij : i ≤ j) : load γ j ≤ load γ i :=
  sub_le_sub_right (one_div_le_one_div_of_le (h.restShare_pos i.2)
    (h.restShare_mono (Nat.succ_le_succ hij))) _

end IsPlan

/-! ### The equilibrium -/

variable (h : Fin K → ℝ≥0) (s : ℝ≥0) (R : Fin K → ℝ) (f : ℝ → ℝ)

/-- The noise plus the received powers of the users before user `k`. -/
@[expose]
noncomputable def heard (p : Fin K → ℝ≥0) (k : ℕ) : ℝ :=
  s + ∑ j : Fin K with j.val < k, (h j * p j : ℝ)

variable {h s R f} {γ : Fin K → ℝ}

private theorem heard_succ (p : Fin K → ℝ≥0) (i : Fin K) :
    heard h s p (i.val + 1) = heard h s p i + h i * p i := by
  have : (univ.filter fun j : Fin K => j.val < i.val + 1) =
      insert i (univ.filter fun j : Fin K => j.val < i.val) := by
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
    omega
  rw [heard, heard, this, sum_insert (by simp)]
  ring

private theorem heard_pos (hs : 0 < s) (p : Fin K → ℝ≥0) (k : ℕ) : 0 < heard h s p k :=
  add_pos_of_pos_of_nonneg (by exact_mod_cast hs) (sum_nonneg fun j _ => by positivity)

private theorem heard_congr {p q : Fin K → ℝ≥0} {k : ℕ}
    (hpq : ∀ j : Fin K, j.val < k → p j = q j) : heard h s p k = heard h s q k := by
  rw [heard, heard]
  exact congrArg _ (sum_congr rfl fun j hj => by rw [hpq j (mem_filter.1 hj).2])

private theorem interference_eq (p : Fin K → ℝ≥0) (i : Fin K) :
    (interference h s p i : ℝ) = heard h s p K - h i * p i := by
  have h1 : heard h s p K = s + ∑ j, (h j * p j : ℝ) := by
    rw [heard, filter_true_of_mem fun j _ => j.2]
  rw [h1, ← add_sum_erase _ _ (mem_univ i), interference]
  push_cast
  ring

/-- User `i` follows the plan if the received power is the right part of the power so far. -/
private def Follows (h : Fin K → ℝ≥0) (s : ℝ≥0) (γ : Fin K → ℝ) (p : Fin K → ℝ≥0) (i : Fin K) :
    Prop :=
  (h i * p i : ℝ) = powerShare γ i / restShare γ i * heard h s p i

variable (hγ : IsPlan f γ)

include hγ in
/-- If the users from `k` on follow the plan, then they multiply the power at the receiver by a
fixed factor. -/
private theorem heard_last {p : Fin K → ℝ≥0} {k : ℕ} (hk : k ≤ K)
    (hp : ∀ j : Fin K, k ≤ j.val → Follows h s γ p j) :
    heard h s p K = heard h s p k / restShare γ k := by
  suffices ∀ l, k ≤ l → l ≤ K → heard h s p l / restShare γ l = heard h s p k / restShare γ k by
    simpa [restShare_last] using this K hk le_rfl
  intro l hl
  induction l, hl using Nat.le_induction with
  | base => exact fun _ => rfl
  | succ l hl ih =>
    intro hlK
    rw [← ih (by omega), heard_succ p ⟨l, hlK⟩, hp ⟨l, hlK⟩ hl]
    have h1 := (hγ.restShare_pos (k := l) (by omega)).ne'
    have h2 := (hγ.restShare_pos hlK).ne'
    have h3 := restShare_succ γ ⟨l, hlK⟩
    simp only at h3 ⊢
    field_simp
    rw [h3]
    ring

include hγ in
/-- The payoff of user `i` if the later users follow the plan. -/
private theorem efficiency_eq (hh : ∀ i, 0 < h i) (hs : 0 < s) {p : Fin K → ℝ≥0} {i : Fin K}
    (hp : ∀ j, i < j → Follows h s γ p j) :
    ∃ x : ℝ, 0 ≤ x ∧ load γ i * x < 1 ∧ (x = γ i ↔ Follows h s γ p i) ∧
      efficiency h s R f p i =
        R i * h i * (restShare γ (i.val + 1) / heard h s p i) *
          loadedEfficiency f (load γ i) x := by
  have hY := heard_pos (h := h) hs p i
  have hρ := hγ.restShare_pos (k := i.val + 1) i.2
  have hρ1 := hγ.restShare_le_one (i.val + 1)
  have hρ' := hγ.restShare_pos (k := i.val) i.2.le
  have hh' : (0 : ℝ) < h i := by exact_mod_cast hh i
  have hlast := heard_last hγ (h := h) (s := s) (p := p) (k := i.val + 1) i.2 hp
  have hI := interference_eq (h := h) (s := s) p i
  rw [hlast, heard_succ] at hI
  have hrest := restShare_succ γ i
  have hγi := (hγ i).pos
  generalize hYe : heard h s p i = Y at *
  generalize hρe : restShare γ (i.val + 1) = ρ at *
  have ha : (0 : ℝ) ≤ h i * p i := by positivity
  have hIpos : (0 : ℝ) < interference h s p i := by
    rw [hI, sub_pos, lt_div_iff₀ hρ]
    nlinarith
  have hload : load γ i = 1 / ρ - 1 := by rw [load, hρe]
  have h1 : 1 - load γ i * (h i * p i / interference h s p i) =
      Y / ρ / interference h s p i := by
    rw [hload]
    field_simp
    rw [hI]
    field_simp
    ring
  refine ⟨h i * p i / interference h s p i, by positivity, ?_, ?_, ?_⟩
  · have : 0 < Y / ρ / interference h s p i := by positivity
    linarith
  · rw [Follows, div_eq_iff hIpos.ne', hI, div_mul_eq_mul_div, eq_div_iff hρ'.ne', hrest,
      powerShare]
    generalize (h i * p i : ℝ) = a at *
    have e1 : a = γ i * ((Y + a) / ρ - a) ↔ a * ρ = γ i * (Y + a - a * ρ) := by
      field_simp
    have hγ1 : 1 + γ i ≠ 0 := by linarith
    have e2 : a * (ρ - γ i / (1 + γ i)) = γ i / (1 + γ i) * Y ↔
        a * (ρ * (1 + γ i) - γ i) = γ i * Y := by
      field_simp
    rw [e1, hYe, e2]
    constructor <;> intro h <;> linear_combination h
  · rw [efficiency, loadedEfficiency, h1]
    rcases eq_or_ne (p i) 0 with h0 | h0
    · simp [h0]
    · have : (p i : ℝ) ≠ 0 := by exact_mod_cast h0
      field_simp

variable (hh : ∀ i, 0 < h i) (hs : 0 < s) (hR : ∀ i, 0 < R i)

include hγ hh hs hR in
/-- **The equilibrium.** Let the ratios `γ` be a plan. A strategy profile is a subgame-perfect
equilibrium if and only if each user `i` always chooses the following power: the received power is
`powerShare γ i / restShare γ i` times the noise and the received powers of the users before.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), §7.5.1. -/
theorem isOrderedEquilibrium_iff {σ : Fin K → (Fin K → ℝ≥0) → ℝ≥0} (hσ : UsesPast σ) :
    IsOrderedEquilibrium (efficiency h s R f) σ ↔
      ∀ i p, (h i * σ i p : ℝ) = powerShare γ i / restShare γ i * heard h s p i := by
  -- If a user follows the plan, then this is better than all other powers.
  have key {p q : Fin K → ℝ≥0} {i : Fin K} (hpq : ∀ j < i, q j = p j)
      (hp : ∀ j, i ≤ j → Follows h s γ p j) (hq : ∀ j, i < j → Follows h s γ q j) :
      efficiency h s R f q i ≤ efficiency h s R f p i ∧
        (efficiency h s R f q i = efficiency h s R f p i → Follows h s γ q i) := by
    obtain ⟨x, -, -, hx, ex⟩ := efficiency_eq (R := R) hγ hh hs (i := i) fun j hj => hp j hj.le
    obtain ⟨y, hy0, hy1, hy, ey⟩ := efficiency_eq (R := R) hγ hh hs hq
    rw [ex, ey, hx.2 (hp i le_rfl), heard_congr (p := q) (q := p) fun j hj => hpq j hj]
    have hpos : 0 < R i * h i * (restShare γ (i.val + 1) / heard h s p i) :=
      mul_pos (mul_pos (hR i) (by exact_mod_cast hh i))
        (div_pos (hγ.restShare_pos i.2) (heard_pos hs p i))
    rcases eq_or_ne y (γ i) with rfl | hne
    · exact ⟨le_rfl, fun _ => hy.1 rfl⟩
    · have := mul_lt_mul_of_pos_left ((hγ i).lt_of_ne y hy0 hy1 hne) hpos
      exact ⟨this.le, fun h => absurd h this.ne⟩
  constructor
  · intro hE i
    induction i using WellFoundedGT.induction with
    | ind i ih =>
      intro y
      -- Let user `i` follow the strategy, or choose the power of the plan.
      obtain ⟨q, hq1, hq2⟩ := hσ.exists_play_of_mem {j | j < i} y
      have hh' : (0 : ℝ) < h i := by exact_mod_cast hh i
      let a : ℝ≥0 := ⟨powerShare γ i / restShare γ i * heard h s y i / h i,
        div_nonneg (mul_nonneg (div_nonneg (hγ.powerShare_pos i).le (hγ.restShare_pos i.2.le).le)
          (heard_pos hs y i).le) hh'.le⟩
      obtain ⟨p, hp1, hp2⟩ := hσ.exists_play_of_mem {j | j ≤ i} (Function.update y i a)
      have hpy (j : Fin K) (hj : j < i) : p j = y j :=
        (hp1 j hj.le).trans (Function.update_of_ne hj.ne _ _)
      have hpq (j : Fin K) (hj : j < i) : q j = p j := (hq1 j hj).trans (hpy j hj).symm
      have hpi : Follows h s γ p i := by
        rw [Follows, hp1 i (le_refl i), Function.update_self, heard_congr (q := y) hpy]
        exact mul_div_cancel₀ _ hh'.ne'
      have hlater (r : Fin K → ℝ≥0) (hr : ∀ j, i < j → r j = σ j r) (j : Fin K) (hj : i < j) :
          Follows h s γ r j := by
        rw [Follows, hr j hj]
        exact ih j hj r
      have hql := hlater q fun j hj => hq2 j hj.not_gt
      have hpl := hlater p fun j hj => hp2 j hj.not_ge
      obtain ⟨h1, h2⟩ := key hpq (fun j hj => hj.eq_or_lt.elim (fun h => h ▸ hpi) (hpl j)) hql
      have h3 := hE i q p (fun j hj => (hpq j hj).symm) (fun j hj => hq2 j hj.not_gt)
        fun j hj => hp2 j hj.not_ge
      have h4 := h2 (h1.antisymm h3)
      rw [Follows, hq2 i (lt_irrefl i), hσ i q y fun j hj => hq1 j hj,
        heard_congr (q := y) fun j hj => hq1 j hj] at h4
      exact h4
  · intro hplan i p q hpq hp hq
    refine (key hpq (fun j hj => ?_) fun j hj => ?_).1
    · rw [Follows, hp j hj]
      exact hplan j p
    · rw [Follows, hq j hj]
      exact hplan j q

include hγ hh hs hR in
/-- **The powers in the equilibrium.** The received power of user `i` is the part `powerShare γ i`
of the total power `s / restShare γ 0`.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), equation
(7.14). -/
theorem received_eq {σ : Fin K → (Fin K → ℝ≥0) → ℝ≥0} (hσ : UsesPast σ)
    (hE : IsOrderedEquilibrium (efficiency h s R f) σ) {p : Fin K → ℝ≥0} (hp : ∀ i, p i = σ i p)
    (i : Fin K) : (h i * p i : ℝ) = powerShare γ i * (s / restShare γ 0) := by
  have hplan := (isOrderedEquilibrium_iff hγ hh hs hR hσ).1 hE
  have hF (j : Fin K) : Follows h s γ p j := by
    rw [Follows, hp j]
    exact hplan j p
  have h0 : heard h s p 0 = s := by simp [heard]
  have h1 := heard_last hγ (Nat.zero_le K) fun j _ => hF j
  have h2 := heard_last hγ i.2.le fun j _ => hF j
  rw [h1, h0] at h2
  rw [hF i, h2]
  ring

/-- The payoff at position `i` of the order, for a user with the product `1` of rate and channel
gain. -/
@[expose]
noncomputable def effectiveness (f : ℝ → ℝ) (s : ℝ) (γ : Fin K → ℝ) (i : Fin K) : ℝ :=
  f (γ i) / γ i * (1 + γ i) * (restShare γ 0 / s)

private theorem IsPlan.one_sub_load_mul (hγ : IsPlan f γ) (i : Fin K) (x : ℝ) (hx : 0 < x) :
    1 - load γ i * x =
      (restShare γ (i.val + 1) - x / (1 + x)) * (1 + x) / restShare γ (i.val + 1) := by
  have h1 := (hγ.restShare_pos (k := i.val + 1) i.2).ne'
  have h2 : 1 + x ≠ 0 := by linarith
  rw [load]
  field_simp
  ring

include hγ hh hs hR in
/-- The payoff of user `i` in the equilibrium. Only the factor `R i * h i` depends on the user, and
the rest only depends on the position in the order. -/
theorem efficiency_eq_effectiveness {σ : Fin K → (Fin K → ℝ≥0) → ℝ≥0} (hσ : UsesPast σ)
    (hE : IsOrderedEquilibrium (efficiency h s R f) σ) {p : Fin K → ℝ≥0} (hp : ∀ i, p i = σ i p)
    (i : Fin K) : efficiency h s R f p i = R i * h i * effectiveness f s γ i := by
  have hplan := (isOrderedEquilibrium_iff hγ hh hs hR hσ).1 hE
  have hF (j : Fin K) : Follows h s γ p j := by
    rw [Follows, hp j]
    exact hplan j p
  obtain ⟨x, -, -, hx, ex⟩ := efficiency_eq (R := R) hγ hh hs (i := i) fun j _ => hF j
  have h0 : heard h s p 0 = s := by simp [heard]
  have h1 := heard_last hγ (Nat.zero_le K) fun j _ => hF j
  have h2 := heard_last hγ i.2.le fun j _ => hF j
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have r0 := (hγ.restShare_pos (Nat.zero_le K)).ne'
  have r1 := (hγ.restShare_pos i.2.le).ne'
  have r2 := (hγ.restShare_pos (k := i.val + 1) i.2).ne'
  have hY : heard h s p i = s * restShare γ i / restShare γ 0 := by
    rw [h1, h0, eq_div_iff r1] at h2
    rw [← h2]
    ring
  have hg := (hγ i).pos.ne'
  rw [ex, hx.2 (hF i), hY, loadedEfficiency, hγ.one_sub_load_mul i _ (hγ i).pos, effectiveness,
    ← powerShare, ← restShare_succ]
  field_simp

/-! ### Who gains? -/

include hγ in
/-- **Later users have an advantage.** A later position in the order is at least as good as an
earlier one.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), §7.5.1,
after Proposition 180. -/
theorem effectiveness_mono (s : ℝ≥0) : Monotone (effectiveness f s γ) := fun i j hij => by
  obtain ⟨h1, h2⟩ := (hγ i).mono (hγ j) (hγ.load_nonneg j) (hγ.load_anti hij)
  have hg : 0 < f (γ i) / γ i := by
    have := (hγ i).value_pos
    rw [loadedEfficiency_eq] at this
    exact pos_of_mul_pos_left this (by linarith [(hγ i).mul_lt_one])
  have h3 := (hγ i).pos
  have h4 := (hγ.restShare_pos (Nat.zero_le K)).le
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul h2 (by linarith) (by linarith) (hg.le.trans h2)) (div_nonneg h4 s.2)

include hγ hh hs hR in
/-- **Every user gains by the order.** Let `q` be the equilibrium of the game in which all users
move at the same time. Then each user gets at least as much in the equilibrium with an order.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011),
Proposition 180. The book does not give a proof. -/
theorem efficiency_nash_le {β : ℝ≥0} (hf : IsPeak f β) {q : Fin K → ℝ≥0}
    (hq : (game h s R f).IsNashEquilibrium q) {σ : Fin K → (Fin K → ℝ≥0) → ℝ≥0}
    (hσ : UsesPast σ) (hE : IsOrderedEquilibrium (efficiency h s R f) σ) {p : Fin K → ℝ≥0}
    (hp : ∀ i, p i = σ i p) (i : Fin K) :
    efficiency h s R f q i ≤ efficiency h s R f p i := by
  have : Nonempty (Fin K) := ⟨i⟩
  have hlt := (exists_isNashEquilibrium_iff hh hs hR hf).1 ⟨q, hq⟩
  have hq' := (isNashEquilibrium_iff hh hs hR hf hlt q).1 hq
  rw [Fintype.card_fin] at hlt hq'
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have hh' : (0 : ℝ) < h i := by exact_mod_cast hh i
  have hβ : (0 : ℝ) < β := hf.pos
  have hβ1 : (0 : ℝ) < 1 + β := by linarith
  have hd : 0 < 1 - ((K : ℝ) - 1) * β := by linarith
  -- The payoff without an order.
  have hqe : efficiency h s R f q i =
      R i * h i * (f β / β * (1 - ((K : ℝ) - 1) * β) / s) := by
    have hqi := hq' i
    have hq0 : (q i : ℝ) ≠ 0 := fun h0 => by
      rw [h0, mul_zero] at hqi
      exact (div_pos (mul_pos hβ hs') hd).ne hqi
    have hI : (interference h s q i : ℝ) = s / (1 - ((K : ℝ) - 1) * β) := by
      rw [interference]
      push_cast
      rw [sum_congr rfl fun j _ => hq' j, sum_const, card_erase_of_mem (mem_univ i), card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_pred i.pos]
      field_simp
      ring
    have hx : (h i * q i : ℝ) / interference h s q i = β := by
      rw [hqi, hI, div_div_div_cancel_right₀ hd.ne', mul_div_cancel_right₀ _ hs'.ne']
    have hq1 : (q i : ℝ) = β * s / (1 - ((K : ℝ) - 1) * β) / h i := by
      rw [← hqi]
      field_simp
    rw [efficiency, hx, hq1]
    field_simp
  rw [efficiency_eq_effectiveness hγ hh hs hR hσ hE hp i, hqe]
  refine mul_le_mul_of_nonneg_left ?_ (mul_pos (hR i) hh').le
  rw [effectiveness, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ hs'.le
  -- All parts of the total power are at most as large as without an order.
  have hle (j : Fin K) : powerShare γ j ≤ β / (1 + β) := by
    have := ((hγ j).mono hf.isTarget le_rfl (hγ.load_nonneg j)).1
    rw [powerShare, div_le_div_iff₀ (by linarith [(hγ j).pos]) hβ1]
    linarith
  have hsum : 1 - ((K : ℝ) - 1) * (β / (1 + β)) ≤ restShare γ 0 + powerShare γ i := by
    have h1 : restShare γ 0 = 1 - ∑ j, powerShare γ j := by simp [restShare]
    have h2 := sum_le_card_nsmul (univ.erase i) (powerShare γ) _ fun j _ => hle j
    rw [card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_pred i.pos] at h2
    rw [h1, ← add_sum_erase _ _ (mem_univ i)]
    linarith
  have hrest := restShare_succ γ i
  have hE0 := hγ.restShare_pos i.2.le
  have hr0 := hγ.restShare_pos (Nat.zero_le K)
  have hM : restShare γ 0 ≤ restShare γ i := hγ.restShare_mono (Nat.zero_le _)
  have hW : 1 - ((K : ℝ) - 1) * β =
      (1 - ((K : ℝ) - 1) * (β / (1 + β)) - β / (1 + β)) * (1 + β) := by
    field_simp
    ring
  have hW0 : 0 < 1 - ((K : ℝ) - 1) * (β / (1 + β)) - β / (1 + β) := by
    rw [hW] at hd
    exact pos_of_mul_pos_left hd hβ1.le
  have hθ := hle i
  have hgβ : 0 < f β / β := by
    have := hf.isTarget.value_pos
    simpa [loadedEfficiency] using this
  have hsum' : 1 - ((K : ℝ) - 1) * (β / (1 + β)) - β / (1 + β) ≤
      restShare γ 0 + powerShare γ i - β / (1 + β) := by linarith
  -- Compare the own ratio with the ratio `β`.
  have hcomp : f β / β * (1 + β) * (restShare γ (i.val + 1) - β / (1 + β)) ≤
      f (γ i) / γ i * (1 + γ i) * restShare γ i := by
    have hD := hγ.restShare_pos (k := i.val + 1) i.2
    have h1 := hγ.one_sub_load_mul i β hβ
    have h2 := hγ.one_sub_load_mul i (γ i) (hγ i).pos
    rw [← powerShare, ← hrest] at h2
    have h3 : load γ i * β < 1 := by
      have : 0 < 1 - load γ i * β := by
        rw [h1]
        exact div_pos (mul_pos (by linarith) hβ1) hD
      linarith
    have h4 : loadedEfficiency f (load γ i) β ≤ loadedEfficiency f (load γ i) (γ i) := by
      rcases eq_or_ne (β : ℝ) (γ i) with h | h
      · rw [h]
      · exact ((hγ i).lt_of_ne β hβ.le h3 h).le
    rw [loadedEfficiency_eq, loadedEfficiency_eq, h1, h2, ← mul_div_assoc, ← mul_div_assoc,
      div_le_div_iff_of_pos_right hD] at h4
    linarith
  rw [hW]
  generalize f (γ i) / γ i * (1 + γ i) = G at *
  have hGβ : 0 < f β / β * (1 + β) := mul_pos hgβ hβ1
  rw [show f β / β * ((1 - ((K : ℝ) - 1) * (β / (1 + β)) - β / (1 + β)) * (1 + β)) =
    f β / β * (1 + β) * (1 - ((K : ℝ) - 1) * (β / (1 + β)) - β / (1 + β)) by ring]
  generalize f β / β * (1 + β) = G' at *
  generalize 1 - ((K : ℝ) - 1) * (β / (1 + β)) - β / (1 + β) = W at *
  refine le_of_mul_le_mul_right ?_ hE0
  have a1 := mul_le_mul_of_nonneg_right hcomp hr0.le
  have a2 : W * restShare γ i ≤
      (restShare γ (i.val + 1) - β / (1 + β)) * restShare γ 0 := by
    nlinarith [mul_nonneg (sub_nonneg.2 hθ) (sub_nonneg.2 hM),
      mul_nonneg (sub_nonneg.2 hsum') hE0.le]
  have a3 := mul_le_mul_of_nonneg_left a2 hGβ.le
  linarith

include hs in
/-- **The best order.** Let the users be sorted by the product of rate and channel gain, and let
the user with the smallest product move first. Then the sum of all payoffs is at least as large as
for each other order `π`. Here `p` and `p'` are the plays in the equilibria for the two orders.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011),
Proposition 181. -/
theorem welfare_perm_le (hγ : IsPlan f γ) (hh : ∀ i, 0 < h i) (hR : ∀ i, 0 < R i)
    (hsort : Monotone fun i => R i * h i) (π : Equiv.Perm (Fin K))
    {σ σ' : Fin K → (Fin K → ℝ≥0) → ℝ≥0} (hσ : UsesPast σ) (hσ' : UsesPast σ')
    (hE : IsOrderedEquilibrium (efficiency h s R f) σ)
    (hE' : IsOrderedEquilibrium (efficiency (h ∘ π) s (R ∘ π) f) σ') {p p' : Fin K → ℝ≥0}
    (hp : ∀ i, p i = σ i p) (hp' : ∀ i, p' i = σ' i p') :
    ∑ i, efficiency (h ∘ π) s (R ∘ π) f p' i ≤ ∑ i, efficiency h s R f p i := by
  rw [sum_congr rfl fun i _ => efficiency_eq_effectiveness hγ hh hs hR hσ hE hp i,
    sum_congr rfl fun i _ => efficiency_eq_effectiveness (h := h ∘ π) (R := R ∘ π) hγ
      (fun i => hh (π i)) hs (fun i => hR (π i)) hσ' hE' hp' i]
  exact (hsort.monovary (effectiveness_mono hγ s)).sum_comp_perm_mul_le_sum_mul

/-! ### Existence -/

include hγ hh hs hR in
/-- Each plan leads to an equilibrium. -/
theorem exists_isOrderedEquilibrium :
    ∃ σ : Fin K → (Fin K → ℝ≥0) → ℝ≥0, UsesPast σ ∧
      IsOrderedEquilibrium (efficiency h s R f) σ := by
  have hpos (i : Fin K) (p : Fin K → ℝ≥0) :
      0 ≤ powerShare γ i / restShare γ i * heard h s p i / h i :=
    div_nonneg (mul_nonneg (div_nonneg (hγ.powerShare_pos i).le (hγ.restShare_pos i.2.le).le)
      (heard_pos hs p i).le) (h i).2
  let σ : Fin K → (Fin K → ℝ≥0) → ℝ≥0 := fun i p => ⟨_, hpos i p⟩
  have hσ : UsesPast σ := fun i p q hpq => by
    refine Subtype.ext ?_
    change powerShare γ i / restShare γ i * heard h s p i / h i =
      powerShare γ i / restShare γ i * heard h s q i / h i
    rw [heard_congr (q := q) fun j hj => hpq j hj]
  refine ⟨σ, hσ, (isOrderedEquilibrium_iff hγ hh hs hR hσ).2 fun i p => ?_⟩
  have hh' : (h i : ℝ) ≠ 0 := by exact_mod_cast (hh i).ne'
  exact mul_div_cancel₀ _ hh'

end

end GameTheoryLib.Examples.PowerControl
