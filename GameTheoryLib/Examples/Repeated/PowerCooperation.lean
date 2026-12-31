module

public import GameTheoryLib.Examples.ExtensiveForm.PowerHierarchy
public import GameTheoryLib.Repeated.Discounted.Automaton

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Power control again and again

This continues the example `PowerControl`: `K` transmitters share one channel, and each one wants
many successful transmissions per unit of power. In the equilibrium, all of them use too much power.
Now they play this game again and again. After each round, the game stops with the probability
`1 - δ`.

The users agree on lower powers. They cannot see the powers of the others. They only see the total
power at the receiver. If this total is ever different from the total of the agreement, then all
users return to the equilibrium of one round, for all time. We call this the *grim plan*.

- `isSubgamePerfect_grimPlan_iff`: the exact condition on `δ` for the grim plan to be a
  subgame-perfect equilibrium.
- `isSubgamePerfect_grimPlan_of_le`: the condition of the book is sufficient.
- `exists_isSubgamePerfect_grimPlan`: patient users can always keep the agreement.

The file `PowerForgiveness` has an example with numbers.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), §7.6.1.
-/

namespace GameTheoryLib.Examples.PowerControl

public section

open Finset Function RepeatedGame
open scoped NNReal

variable {N : Type*} [Fintype N] [DecidableEq N]

/-- The powers for which all users have the same received power and the ratio `g`.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), equations
(7.5) and (7.28). -/
@[expose]
noncomputable def equalPowers (h : N → ℝ≥0) (s : ℝ≥0) (g : ℝ) (i : N) : ℝ≥0 :=
  Real.toNNReal (s * g / (1 - ((Fintype.card N : ℝ) - 1) * g)) / h i

/-- The noise plus the received powers of all users. All users see this number after each round.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), equation
(7.21). -/
@[expose]
noncomputable def signal (h : N → ℝ≥0) (s : ℝ≥0) (p : N → ℝ≥0) : ℝ≥0 :=
  s + ∑ i, h i * p i

variable {h : N → ℝ≥0} {s : ℝ≥0} {R : N → ℝ} {f : ℝ → ℝ} {β : ℝ≥0} {γ δ : ℝ}

section Values

variable (hh : ∀ i, 0 < h i) (hs : 0 < s)

include hh in
omit [DecidableEq N] in
/-- The received power of each user. -/
theorem mul_equalPowers {g : ℝ} (hg : 0 ≤ g) (hg1 : ((Fintype.card N : ℝ) - 1) * g < 1) (i : N) :
    (h i * equalPowers h s g i : ℝ) = s * g / (1 - ((Fintype.card N : ℝ) - 1) * g) := by
  have hh' : (h i : ℝ) ≠ 0 := by exact_mod_cast (hh i).ne'
  rw [equalPowers, NNReal.coe_div, Real.coe_toNNReal _ (div_nonneg (by positivity) (by linarith))]
  exact mul_div_cancel₀ _ hh'

include hh in
omit [DecidableEq N] in
/-- The total power at the receiver. For the powers of the agreement, the book has `2 * s` instead
of `s * (1 + g)`. -/
theorem signal_equalPowers {g : ℝ} (hg : 0 ≤ g) (hg1 : ((Fintype.card N : ℝ) - 1) * g < 1) :
    (signal h s (equalPowers h s g) : ℝ) =
      s * (1 + g) / (1 - ((Fintype.card N : ℝ) - 1) * g) := by
  obtain ⟨d, hd⟩ : ∃ d, d = 1 - ((Fintype.card N : ℝ) - 1) * g := ⟨_, rfl⟩
  have hd0 : d ≠ 0 := by linarith
  rw [signal]
  push_cast
  rw [sum_congr rfl fun i _ => mul_equalPowers hh hg hg1 i, sum_const, card_univ, nsmul_eq_mul,
    ← hd]
  field_simp
  rw [hd]
  ring

include hh in
/-- The noise plus the received powers of the others, if all users have the ratio `g`. -/
theorem interference_equalPowers {g : ℝ} (hg : 0 ≤ g)
    (hg1 : ((Fintype.card N : ℝ) - 1) * g < 1) (i : N) :
    (interference h s (equalPowers h s g) i : ℝ) =
      s / (1 - ((Fintype.card N : ℝ) - 1) * g) := by
  obtain ⟨d, hd⟩ : ∃ d, d = 1 - ((Fintype.card N : ℝ) - 1) * g := ⟨_, rfl⟩
  have hd0 : d ≠ 0 := by linarith
  have : Nonempty N := ⟨i⟩
  rw [interference]
  push_cast
  rw [sum_congr rfl fun j _ => mul_equalPowers hh hg hg1 j, sum_const,
    card_erase_of_mem (mem_univ i), card_univ, nsmul_eq_mul, Nat.cast_pred Fintype.card_pos, ← hd]
  field_simp
  rw [hd]
  ring

include hh hs in
/-- The payoff of user `i` with the power `a`, if all others have the ratio `g`. -/
theorem efficiency_update_equalPowers {g : ℝ} (hg : 0 ≤ g)
    (hg1 : ((Fintype.card N : ℝ) - 1) * g < 1) (i : N) (a : ℝ≥0) :
    ∃ z : ℝ, 0 ≤ z ∧ z = h i * a * (1 - ((Fintype.card N : ℝ) - 1) * g) / s ∧
      efficiency h s R f (update (equalPowers h s g) i a) i =
        R i * h i / s * (f z / z * (1 - ((Fintype.card N : ℝ) - 1) * g)) := by
  have hs' : (s : ℝ) ≠ 0 := by exact_mod_cast hs.ne'
  have hd : 0 < 1 - ((Fintype.card N : ℝ) - 1) * g := by linarith
  refine ⟨_, ?_, rfl, ?_⟩
  · positivity
  · rw [efficiency_update hh hs, interference_equalPowers hh hg hg1 i]
    simp only [div_div_eq_mul_div]
    ring

include hh hs in
/-- The payoff of user `i` if all users have the ratio `g`. -/
theorem efficiency_equalPowers {g : ℝ} (hg : 0 ≤ g) (hg1 : ((Fintype.card N : ℝ) - 1) * g < 1)
    (i : N) : efficiency h s R f (equalPowers h s g) i =
      R i * h i / s * loadedEfficiency f ((Fintype.card N : ℝ) - 1) g := by
  have hs' : (s : ℝ) ≠ 0 := by exact_mod_cast hs.ne'
  have hd : 1 - ((Fintype.card N : ℝ) - 1) * g ≠ 0 := by linarith
  obtain ⟨z, -, hz, he⟩ := efficiency_update_equalPowers (R := R) (f := f) hh hs hg hg1 i
    (equalPowers h s g i)
  have hzg : z = g := by
    rw [hz, mul_equalPowers hh hg hg1 i, div_mul_cancel₀ _ hd, mul_div_cancel_left₀ _ hs']
  rw [update_eq_self, hzg] at he
  rw [he, loadedEfficiency]
  ring

include hh in
/-- If exactly one user changes the power, then all users see this in the total power. -/
theorem signal_update_eq_iff (p : N → ℝ≥0) (i : N) (a : ℝ≥0) :
    signal h s (update p i a) = signal h s p ↔ a = p i := by
  have h1 : ∑ j ∈ univ.erase i, h j * update p i a j = ∑ j ∈ univ.erase i, h j * p j :=
    sum_congr rfl fun j hj => by rw [update_of_ne (ne_of_mem_erase hj)]
  rw [signal, signal, ← add_sum_erase _ _ (mem_univ i), ← add_sum_erase _ _ (mem_univ i), h1,
    update_self, add_right_inj, add_left_inj, mul_right_inj' (hh i).ne']

include hh hs in
/-- The payoffs of one round are bounded. -/
theorem boundedPayoff_game (hR : ∀ i, 0 < R i) (hf : IsPeak f β) (hf0 : ∀ x, 0 ≤ f x) (i : N) :
    (game h s R f).BoundedPayoff i := by
  have hβ := hf.pos
  suffices ∀ p : N → ℝ≥0, |efficiency h s R f p i| ≤ R i * (h i / s) * (f β / β) from ⟨_, this⟩
  intro p
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have hI : (s : ℝ) ≤ interference h s p i := by
    exact_mod_cast (le_self_add : s ≤ s + ∑ j ∈ univ.erase i, h j * p j)
  have hR' := hR i
  have he := efficiency_update (R := R) (f := f) hh hs p i (p i)
  rw [update_eq_self] at he
  rw [he]
  have hz : (0 : ℝ) ≤ h i * p i / interference h s p i := by positivity
  have h1 : 0 ≤ f (h i * p i / interference h s p i) / (h i * p i / interference h s p i) :=
    div_nonneg (hf0 _) hz
  have h2 : f (h i * p i / interference h s p i) / (h i * p i / interference h s p i) ≤
      f β / β := by
    rcases le_or_gt (h i * p i / interference h s p i : ℝ) β with hle | hlt
    · exact hf.strictMonoOn.monotoneOn ⟨hz, hle⟩ ⟨hβ.le, le_rfl⟩ hle
    · exact (hf.lt_of_gt _ hlt).le
  rw [abs_of_nonneg (by positivity)]
  gcongr

end Values

/-! ### The grim plan -/

variable (h s R f) in
/-- The repeated game. Here `δ` is the probability that there is another round. -/
@[expose]
noncomputable def repeatedPowerGame (h₀ : 0 ≤ δ) (h₁ : δ < 1) : RepeatedGame N :=
  (game h s R f).repeated δ h₀ h₁

variable (h s R f) in
open Classical in
/-- **The grim plan.** In the state `true`, all users have the ratio `γ` of the agreement. In the
state `false`, they have the ratio `β` of the equilibrium of one round. The state changes from
`true` to `false` if the total power is not the one of the agreement. It never changes back.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), equation
(7.27). -/
@[expose]
noncomputable def grimPlan (h₀ : 0 ≤ δ) (h₁ : δ < 1) (β γ : ℝ) :
    (repeatedPowerGame h s R f h₀ h₁).Automaton Bool where
  output b := equalPowers h s (if b then γ else β)
  step b p := b && decide (signal h s p = signal h s (equalPowers h s γ))

private theorem grimPlan_step_of_eq (h₀ : 0 ≤ δ) (h₁ : δ < 1) {b : ℝ} {p : N → ℝ≥0}
    (hp : signal h s p = signal h s (equalPowers h s γ)) :
    (grimPlan h s R f h₀ h₁ b γ).step true p = true := by
  simp [grimPlan, hp]

private theorem grimPlan_step_of_ne (h₀ : 0 ≤ δ) (h₁ : δ < 1) {b : ℝ} {p : N → ℝ≥0}
    (hp : signal h s p ≠ signal h s (equalPowers h s γ)) :
    (grimPlan h s R f h₀ h₁ b γ).step true p = false := by
  simp [grimPlan, hp]

omit [Fintype N] [DecidableEq N] in
/-- If the plan stays in one state, then the payoff is the payoff of one round. -/
theorem payoffAt_eq_of_step {G : RepeatedGame N} {W : Type*} (A : G.Automaton W) {w : W}
    (hw : A.step w (A.output w) = w) (i : N) :
    G.payoffAt G.discount (A.profile w) i = G.stage.payoff (A.output w) i := by
  have hrun (n : ℕ) : A.run w n = w := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Automaton.run, ih, hw]
  unfold payoffAt pathPayoff
  simp_rw [A.outcome_profile, hrun]
  exact MathlibExtras.discountedAverage_const G.discount_nonneg G.discount_lt_one _

private theorem loadedEfficiency_div (f : ℝ → ℝ) (b x : ℝ) :
    loadedEfficiency f b x = f x / x * (1 - b * x) := by
  rw [loadedEfficiency]
  ring

/-- **When is the agreement stable?** Let `β` be the best ratio of one round, and let `γ` be the
best ratio if all users have the same ratio. Then the grim plan is a subgame-perfect equilibrium
if and only if the gain of one round, times the probability `1 - δ` to stop, is at most the loss.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), Theorem 185,
which has a stronger condition. -/
theorem isSubgamePerfect_grimPlan_iff [Nonempty N] (hh : ∀ i, 0 < h i) (hs : 0 < s)
    (hR : ∀ i, 0 < R i) (hf : IsPeak f β) (hf0 : ∀ x, 0 ≤ f x)
    (hβ1 : ((Fintype.card N : ℝ) - 1) * β < 1)
    (hγ : IsTarget f ((Fintype.card N : ℝ) - 1) γ) (h₀ : 0 ≤ δ) (h₁ : δ < 1) :
    (repeatedPowerGame h s R f h₀ h₁).IsSubgamePerfect
        ((grimPlan h s R f h₀ h₁ β γ).profile true) ↔
      (1 - δ) * (f β / β * (1 - ((Fintype.card N : ℝ) - 1) * γ) -
          loadedEfficiency f ((Fintype.card N : ℝ) - 1) β) ≤
        loadedEfficiency f ((Fintype.card N : ℝ) - 1) γ -
          loadedEfficiency f ((Fintype.card N : ℝ) - 1) β := by
  have hβ := hf.pos
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have hc (i : N) : 0 < R i * h i / s := by
    have := hR i
    have : (0 : ℝ) < h i := by exact_mod_cast hh i
    positivity
  have hd : 0 < 1 - ((Fintype.card N : ℝ) - 1) * γ := by linarith [hγ.mul_lt_one]
  have hNash : (game h s R f).IsNashEquilibrium (equalPowers h s β) :=
    (isNashEquilibrium_iff hh hs hR hf hβ1 _).2 fun i => by
      rw [mul_equalPowers hh hβ.le hβ1 i, mul_comm (s : ℝ)]
  have vt (i : N) : (game h s R f).payoff (equalPowers h s γ) i =
      R i * h i / s * loadedEfficiency f ((Fintype.card N : ℝ) - 1) γ :=
    efficiency_equalPowers hh hs hγ.pos.le hγ.mul_lt_one i
  have vf (i : N) : (game h s R f).payoff (equalPowers h s β) i =
      R i * h i / s * loadedEfficiency f ((Fintype.card N : ℝ) - 1) β :=
    efficiency_equalPowers hh hs hβ.le hβ1 i
  -- Both states stay the same if all users follow the plan.
  have ht (i : N) := (payoffAt_eq_of_step (grimPlan h s R f h₀ h₁ β γ) (w := true)
    (by simp [grimPlan]) i).trans (vt i)
  have hf' (i : N) := (payoffAt_eq_of_step (grimPlan h s R f h₀ h₁ β γ) (w := false)
    (by simp [grimPlan]) i).trans (vf i)
  -- The best power in one round against the agreement brings the ratio to `β`.
  have hbest (i : N) (a : ℝ≥0) : efficiency h s R f (update (equalPowers h s γ) i a) i ≤
      R i * h i / s * (f β / β * (1 - ((Fintype.card N : ℝ) - 1) * γ)) := by
    obtain ⟨z, hz, -, he⟩ := efficiency_update_equalPowers (R := R) (f := f) hh hs hγ.pos.le
      hγ.mul_lt_one i a
    rw [he]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ hd.le) (hc i).le
    rcases le_or_gt z β with hle | hlt
    · exact hf.strictMonoOn.monotoneOn ⟨hz, hle⟩ ⟨hβ.le, le_rfl⟩ hle
    · exact (hf.lt_of_gt _ hlt).le
  have hstep (i : N) (a : ℝ≥0) (ha : a ≠ equalPowers h s γ i) :
      (grimPlan h s R f h₀ h₁ β γ).step true (update (equalPowers h s γ) i a) = false :=
    grimPlan_step_of_ne h₀ h₁ (mt (signal_update_eq_iff hh _ i a).1 ha)
  rw [Automaton.isSubgamePerfect_iff _ _ (boundedPayoff_game hh hs hR hf hf0)]
  constructor
  · intro hall
    obtain ⟨i⟩ := ‹Nonempty N›
    -- User `i` plays the best power of one round.
    let a : ℝ≥0 := Real.toNNReal (β * s / (1 - ((Fintype.card N : ℝ) - 1) * γ)) / h i
    have ha : (h i * a : ℝ) = β * s / (1 - ((Fintype.card N : ℝ) - 1) * γ) := by
      have hh' : (h i : ℝ) ≠ 0 := by exact_mod_cast (hh i).ne'
      rw [NNReal.coe_div, Real.coe_toNNReal _ (by positivity)]
      exact mul_div_cancel₀ _ hh'
    have hva : efficiency h s R f (update (equalPowers h s γ) i a) i =
        R i * h i / s * (f β / β * (1 - ((Fintype.card N : ℝ) - 1) * γ)) := by
      obtain ⟨z, -, hz, he⟩ := efficiency_update_equalPowers (R := R) (f := f) hh hs hγ.pos.le
        hγ.mul_lt_one i a
      rw [he, hz, ha, div_mul_cancel₀ _ hd.ne', mul_div_cancel_right₀ _ hs'.ne']
    refine le_of_mul_le_mul_left ?_ (hc i)
    rcases eq_or_ne a (equalPowers h s γ i) with hai | hai
    · -- Then both ratios are equal, and there is nothing to gain.
      have hγβ : γ = β := by
        have h1 := mul_equalPowers (s := s) hh hγ.pos.le hγ.mul_lt_one i
        rw [← hai, ha, div_left_inj₀ hd.ne', mul_comm] at h1
        exact (mul_left_cancel₀ hs'.ne' h1).symm
      rw [hγβ, loadedEfficiency_div]
      simp
    · have := hall true ⟨0, Fin.elim0, rfl⟩ i a
      dsimp only at this
      change (1 - δ) * efficiency h s R f (update (equalPowers h s γ) i a) i +
        δ * (repeatedPowerGame h s R f h₀ h₁).payoffAt (repeatedPowerGame h s R f h₀ h₁).discount
          ((grimPlan h s R f h₀ h₁ β γ).profile
            ((grimPlan h s R f h₀ h₁ β γ).step true (update (equalPowers h s γ) i a))) i ≤ _ at this
      rw [hstep i a hai, ht, hf', hva] at this
      linear_combination this
  · intro hle z _ i a
    dsimp only
    cases z with
    | false =>
      change (1 - δ) * efficiency h s R f (update (equalPowers h s β) i a) i +
        δ * (repeatedPowerGame h s R f h₀ h₁).payoffAt (repeatedPowerGame h s R f h₀ h₁).discount
          ((grimPlan h s R f h₀ h₁ β γ).profile false) i ≤ _
      have h1 : efficiency h s R f (update (equalPowers h s β) i a) i ≤ _ :=
        (hNash i a).trans_eq (vf i)
      rw [hf']
      linarith [mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 h₁.le)]
    | true =>
      change (1 - δ) * efficiency h s R f (update (equalPowers h s γ) i a) i +
        δ * (repeatedPowerGame h s R f h₀ h₁).payoffAt (repeatedPowerGame h s R f h₀ h₁).discount
          ((grimPlan h s R f h₀ h₁ β γ).profile
            ((grimPlan h s R f h₀ h₁ β γ).step true (update (equalPowers h s γ) i a))) i ≤ _
      rcases eq_or_ne a (equalPowers h s γ i) with rfl | hai
      · have h1 : (grimPlan h s R f h₀ h₁ β γ).step true
            (update (equalPowers h s γ) i (equalPowers h s γ i)) = true :=
          grimPlan_step_of_eq h₀ h₁ (congrArg _ (update_eq_self _ _))
        rw [h1, ht, update_eq_self]
        rw [show efficiency h s R f (equalPowers h s γ) i = _ from vt i]
        exact le_of_eq (by ring)
      · rw [hstep i a hai, ht, hf']
        have h1 := mul_le_mul_of_nonneg_left (hbest i a) (sub_nonneg.2 h₁.le)
        have h2 := mul_le_mul_of_nonneg_left hle (hc i).le
        linear_combination h1 + h2

/-- **The condition of the book.** Let there be at least two users, and let the probability to stop
be at most the bound (7.26) of the book. Then the grim plan is a subgame-perfect equilibrium.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011),
Theorem 185. -/
theorem isSubgamePerfect_grimPlan_of_le [Nontrivial N] (hh : ∀ i, 0 < h i) (hs : 0 < s)
    (hR : ∀ i, 0 < R i) (hf : IsPeak f β) (hf0 : ∀ x, 0 ≤ f x)
    (hβ1 : ((Fintype.card N : ℝ) - 1) * β < 1)
    (hγ : IsTarget f ((Fintype.card N : ℝ) - 1) γ) (h₀ : 0 ≤ δ) (h₁ : δ < 1)
    (hδ : 1 - δ ≤ (1 - ((Fintype.card N : ℝ) - 1) * γ) / (((Fintype.card N : ℝ) - 1) * γ) *
      (f γ / f β) - (1 - ((Fintype.card N : ℝ) - 1) * β) / (((Fintype.card N : ℝ) - 1) * β)) :
    (repeatedPowerGame h s R f h₀ h₁).IsSubgamePerfect
      ((grimPlan h s R f h₀ h₁ β γ).profile true) := by
  rw [isSubgamePerfect_grimPlan_iff hh hs hR hf hf0 hβ1 hγ h₀ h₁]
  have hK : (0 : ℝ) < (Fintype.card N : ℝ) - 1 := by
    have : (1 : ℝ) < Fintype.card N := by exact_mod_cast Fintype.one_lt_card
    linarith
  have hβ := hf.pos
  have hγ0 := hγ.pos
  have hfβ : 0 < f β := by
    have h1 : 0 < f β / β := by simpa [loadedEfficiency] using hf.isTarget.value_pos
    exact (div_pos_iff_of_pos_right hβ).1 h1
  rw [loadedEfficiency_div, loadedEfficiency_div]
  generalize (Fintype.card N : ℝ) - 1 = k at *
  have h2 := mul_le_mul_of_nonneg_left hδ (mul_pos hK hfβ).le
  have h3 : k * f β * ((1 - k * γ) / (k * γ) * (f γ / f β) - (1 - k * β) / (k * β)) =
      f γ / γ * (1 - k * γ) - f β / β * (1 - k * β) := by
    field_simp
  have h4 : f β / β * (1 - k * γ) - f β / β * (1 - k * β) ≤ k * f β := by
    have : f β / β * (1 - k * γ) - f β / β * (1 - k * β) = k * f β - k * γ * (f β / β) := by
      field_simp
      ring
    rw [this]
    have : 0 < k * γ * (f β / β) := by positivity
    linarith
  rw [h3] at h2
  linarith [mul_le_mul_of_nonneg_left h4 (sub_nonneg.2 h₁.le)]

/-- **Patient users keep the agreement.** Let the agreement be different from the equilibrium of one
round. If the probability of another round is large enough, then the grim plan is a subgame-perfect
equilibrium. -/
theorem exists_isSubgamePerfect_grimPlan [Nonempty N] (hh : ∀ i, 0 < h i) (hs : 0 < s)
    (hR : ∀ i, 0 < R i) (hf : IsPeak f β) (hf0 : ∀ x, 0 ≤ f x)
    (hβ1 : ((Fintype.card N : ℝ) - 1) * β < 1)
    (hγ : IsTarget f ((Fintype.card N : ℝ) - 1) γ) (hne : γ ≠ β) :
    ∃ δ₀ < 1, ∀ δ, δ₀ ≤ δ → ∀ (h₀ : 0 ≤ δ) (h₁ : δ < 1),
      (repeatedPowerGame h s R f h₀ h₁).IsSubgamePerfect
        ((grimPlan h s R f h₀ h₁ β γ).profile true) := by
  have hgain := sub_pos.2 (hγ.lt_of_ne β hf.pos.le hβ1 hne.symm)
  set g := loadedEfficiency f ((Fintype.card N : ℝ) - 1) γ -
    loadedEfficiency f ((Fintype.card N : ℝ) - 1) β
  set d := f β / β * (1 - ((Fintype.card N : ℝ) - 1) * γ) -
    loadedEfficiency f ((Fintype.card N : ℝ) - 1) β
  have hd : 0 < |d| + 1 := by positivity
  refine ⟨1 - g / (|d| + 1), by linarith [div_pos hgain hd], fun δ hδ h₀ h₁ => ?_⟩
  rw [isSubgamePerfect_grimPlan_iff hh hs hR hf hf0 hβ1 hγ h₀ h₁]
  have h1 : (1 - δ) * (|d| + 1) ≤ g := (le_div_iff₀ hd).1 (by linarith)
  have h2 := mul_le_mul_of_nonneg_left (le_abs_self d) (sub_nonneg.2 h₁.le)
  linarith

end

end GameTheoryLib.Examples.PowerControl
