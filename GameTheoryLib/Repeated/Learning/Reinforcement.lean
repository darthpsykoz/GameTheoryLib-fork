module

public import GameTheoryLib.Repeated.Learning.ReinforcementSettling
public import Mathlib.Order.Filter.AtTopBot.Basic

import Mathlib.Tactic.Ring

/-!
# Reinforcement learning

In each round, the players draw their actions from their mixed strategies. Then each player moves
the own strategy a bit towards one of the own actions. A player only has to know the own action and
the own payoff. We study two rules.

* In *cross learning*, the strategy moves towards the last action, and the payoff says how far.
* In the *rule of Bush and Mosteller*, each player has an aspiration level and two actions. If the
  payoff reaches this level, then the strategy moves towards the last action. If not, then it moves
  towards the other action.

A profile reinforces itself if all players move towards their actions from this profile. If the
players come close to it, then they can stay there forever. We show: if each profile has a path to
such a profile, then the strategies come close to one of them, and the probability of the opposite
goes to zero exponentially with the time (`exists_far_le` in
`ReinforcementSettling`). For the rule of Bush and Mosteller,
there is a path if all aspiration levels are low (`canSettle_of_low`), and also for two players with
high aspiration levels, if both can be satisfied at the same time (`canSettle_of_high`).

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), §§6.4.1 and
6.4.2.
-/

namespace GameTheoryLib.Reinforcement

public section

open Convexity Filter MathlibExtras

variable {N : Type*} [Fintype N] [DecidableEq N]

/-! ### Cross learning -/

/-- **Cross learning always settles.** In each round, the strategy of each player moves towards the
own last action, and the payoff says how far. If all payoffs are between zero and one, then the
strategies come close to a pure profile. The probability of the opposite goes to zero
exponentially.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), equation
(6.10). There, the text says that this rule does not converge in general. -/
theorem exists_far_le_cross {G : StrategicGame N ℝ} [∀ i, Finite (G.strategy i)]
    [∀ i, Nonempty (G.strategy i)] (hG : ∀ a i, G.payoff a i ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ C q : ℝ, 0 < q ∧ q < 1 ∧ ∀ (x : ∀ i, MixedStrategy (G.strategy i)) (t : ℕ), ∀ δ > 0, δ ≤ 1 →
      eventWeight (law id G.payoff x t) {y | ∀ a, ¬Close δ a y} ≤ C * q ^ t / √δ := by
  obtain ⟨C, q, hq₀, hq₁, h⟩ := exists_far_le (τ := id) (fun a => ⟨a, rfl, .refl⟩) hG
  refine ⟨C, q, hq₀, hq₁, fun x t δ hδ hδ₁ => ?_⟩
  simpa using h x t δ hδ hδ₁

/-- With cross learning, the players can settle at each profile that has a positive probability at
the start. -/
theorem exists_forall_le_close_cross {G : StrategicGame N ℝ} [∀ i, Finite (G.strategy i)]
    [∀ i, Nonempty (G.strategy i)] (hG : ∀ a i, G.payoff a i ∈ Set.Ioo (0 : ℝ) 1)
    {x : ∀ i, MixedStrategy (G.strategy i)} {a : G.Profile} (hx : ∀ i, 0 < (x i).weights (a i)) :
    ∃ ε > 0, ∀ δ > 0, ∀ᶠ t in atTop,
      ε ≤ eventWeight (law id G.payoff x t) {y | Close δ a y} :=
  exists_forall_le_close (τ := id) (fun a => ⟨a, rfl, .refl⟩) hG rfl hx

/-! ### The rule of Bush and Mosteller -/

section BushMosteller

variable {u : (N → Bool) → N → ℝ} {M l : N → ℝ} {a : N → Bool}

/-- The stimulus of a player with the aspiration level `M i` after the profile `a`: the difference
between the payoff and this level, divided by the largest possible distance.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), equation
(6.8). -/
@[expose] noncomputable def stimulus (u : (N → Bool) → N → ℝ) (M : N → ℝ) (a : N → Bool) (i : N) :
    ℝ :=
  (u a i - M i) / ⨆ b, |u b i - M i|

/-- A player whose payoff reaches the aspiration level moves towards the own last action. A
disappointed player moves towards the other action. -/
@[expose] noncomputable def goal (u : (N → Bool) → N → ℝ) (M : N → ℝ) (a : N → Bool) (i : N) :
    Bool :=
  if M i ≤ u a i then a i else !a i

/-- The size of the change is the learning rate `l i` times the absolute value of the stimulus. -/
@[expose] noncomputable def speed (u : (N → Bool) → N → ℝ) (M l : N → ℝ) (a : N → Bool) (i : N) :
    ℝ :=
  l i * |stimulus u M a i|

omit [Fintype N] [DecidableEq N] in
private theorem abs_sub_le_iSup [Finite N] (a : N → Bool) (i : N) :
    |u a i - M i| ≤ ⨆ b, |u b i - M i| :=
  le_ciSup (f := fun b => |u b i - M i|) (Set.finite_range _).bddAbove a

omit [Fintype N] [DecidableEq N] in
/-- The stimulus is between `-1` and `1`. -/
theorem abs_stimulus_le_one [Finite N] (a : N → Bool) (i : N) : |stimulus u M a i| ≤ 1 := by
  rw [stimulus, abs_div, abs_of_nonneg ((abs_nonneg _).trans (abs_sub_le_iSup a i))]
  exact div_le_one_of_le₀ (abs_sub_le_iSup a i) ((abs_nonneg _).trans (abs_sub_le_iSup a i))

omit [Fintype N] [DecidableEq N] in
private theorem speed_mem_Ioo [Finite N] (hM : ∀ a i, u a i ≠ M i)
    (hl : ∀ i, l i ∈ Set.Ioo (0 : ℝ) 1) (a : N → Bool) (i : N) :
    speed u M l a i ∈ Set.Ioo (0 : ℝ) 1 := by
  have h₁ : 0 < |u a i - M i| := abs_pos.2 (sub_ne_zero.2 (hM a i))
  have h₂ : 0 < |stimulus u M a i| :=
    abs_pos.2 (div_ne_zero (sub_ne_zero.2 (hM a i)) (h₁.trans_le (abs_sub_le_iSup a i)).ne')
  exact ⟨mul_pos (hl i).1 h₂, (mul_le_of_le_one_right (hl i).1.le
    (abs_stimulus_le_one a i)).trans_lt (hl i).2⟩

omit [Fintype N] [DecidableEq N] in
/-- The rule in the form of the book: the new probability of the last action.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), equation
(6.9). -/
theorem weights_revise_goal [Finite N] (hl : ∀ i, l i ∈ Set.Icc (0 : ℝ) 1)
    (x : N → MixedStrategy Bool) (a : N → Bool) (i : N) :
    (revise (A := fun _ => Bool) (goal u M) (speed u M l) x a i).weights (a i) =
      if 0 ≤ stimulus u M a i
        then (x i).weights (a i) + l i * stimulus u M a i * (1 - (x i).weights (a i))
        else (x i).weights (a i) + l i * stimulus u M a i * (x i).weights (a i) := by
  have hs := abs_stimulus_le_one (u := u) (M := M) a i
  have hD : 0 ≤ ⨆ b, |u b i - M i| := (abs_nonneg _).trans (abs_sub_le_iSup a i)
  rw [weights_revise (A := fun _ => Bool)
    ⟨mul_nonneg (hl i).1 (abs_nonneg _), (mul_le_of_le_one_right (hl i).1 hs).trans (hl i).2⟩]
  rcases le_or_gt (M i) (u a i) with h | h
  · have h₁ : 0 ≤ stimulus u M a i := div_nonneg (sub_nonneg.2 h) hD
    rw [ite_eq_left h₁, goal, ite_eq_left h, StdSimplex.weights_single, Finsupp.single_eq_same,
      speed, abs_of_nonneg h₁]
    ring
  · have h₀ : 0 < ⨆ b, |u b i - M i| :=
      (abs_pos.2 (sub_neg.2 h).ne).trans_le (abs_sub_le_iSup a i)
    have h₁ : stimulus u M a i < 0 := div_neg_of_neg_of_pos (sub_neg.2 h) h₀
    rw [ite_eq_right h₁.not_ge, goal, ite_eq_right h.not_ge, StdSimplex.weights_single,
      Finsupp.single_eq_of_ne (by simp), speed, abs_of_neg h₁]
    ring

omit [Fintype N] [DecidableEq N] in
/-- A profile reinforces itself if and only if nobody is disappointed. -/
theorem goal_eq_self_iff : goal u M a = a ↔ ∀ i, M i ≤ u a i := by
  rw [funext_iff]
  refine forall_congr' fun i => ?_
  by_cases h : M i ≤ u a i <;> simp [goal, h]

omit [Fintype N] [DecidableEq N] in
/-- **Low aspirations.** If each player has an action that always gives more than the aspiration
level, then the players can always settle. -/
theorem canSettle_of_low [Finite N] (h : ∀ i, ∃ c, ∀ a, a i = c → M i < u a i) :
    CanSettle (A := fun _ => Bool) (goal u M) := by
  classical
  let := Fintype.ofFinite N
  choose c hc using h
  intro a
  induction hn : (Finset.univ.filter fun i => a i ≠ c i).card using Nat.strong_induction_on
    generalizing a with
  | _ n ih =>
    by_cases ha : goal u M a = a
    · exact ⟨a, ha, .refl⟩
    · have hgoal (i : N) (hi : goal u M a i ≠ a i) : a i ≠ c i ∧ goal u M a i = c i := by
        have h₁ : ¬M i ≤ u a i := fun h => hi (by rw [goal, ite_eq_left h])
        have h₂ : a i ≠ c i := fun h => h₁ (hc i a h).le
        refine ⟨h₂, ?_⟩
        rw [goal, ite_eq_right h₁]
        exact Bool.not_eq.2 h₂
      obtain ⟨i, hi⟩ := Function.ne_iff.1 ha
      have hlt : (Finset.univ.filter fun i => goal u M a i ≠ c i).card < n := by
        rw [← hn]
        refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨fun j hj => ?_, fun he => ?_⟩)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          by_cases hj' : goal u M a j = a j
          · rwa [hj'] at hj
          · exact (hgoal j hj').1
        · have h₁ : i ∈ Finset.univ.filter fun i => a i ≠ c i := by simp [(hgoal i hi).1]
          rw [← he] at h₁
          simp [(hgoal i hi).2] at h₁
      obtain ⟨b, hb, hab⟩ := ih _ hlt (goal u M a) rfl
      exact ⟨b, hb, .head (fun _ => .inr rfl) hab⟩

/-- **High aspirations.** Let two players have aspiration levels such that each action can
disappoint its player. If some profile satisfies both players, then they can always settle. -/
theorem canSettle_of_high {u : (Fin 2 → Bool) → Fin 2 → ℝ} {M : Fin 2 → ℝ}
    (h : ∀ i c, ∃ a : Fin 2 → Bool, a i = c ∧ u a i < M i) {s : Fin 2 → Bool}
    (hs : ∀ i, M i ≤ u s i) : CanSettle (A := fun _ => Bool) (goal u M) := by
  have heq (a b : Fin 2 → Bool) (h₀ : a 0 = b 0) (h₁ : a 1 = b 1) : a = b := by
    funext i
    fin_cases i <;> assumption
  -- A step in which only disappointed players change.
  have hmove (a b : Fin 2 → Bool) (h₀ : b 0 = a 0 ∨ u a 0 < M 0) (h₁ : b 1 = a 1 ∨ u a 1 < M 1) :
      Moves (A := fun _ => Bool) (goal u M) a b := by
    have key (i : Fin 2) (h : b i = a i ∨ u a i < M i) : b i = a i ∨ b i = goal u M a i := by
      rcases h with h | h
      · exact .inl h
      · rw [goal, ite_eq_right h.not_ge]
        cases b i <;> cases a i <;> simp
    intro i
    fin_cases i
    · exact key 0 h₀
    · exact key 1 h₁
  let a₁ : Fin 2 → Bool := ![!s 0, s 1]
  let a₂ : Fin 2 → Bool := ![s 0, !s 1]
  let a₃ : Fin 2 → Bool := ![!s 0, !s 1]
  -- If one player leaves `s`, then the other one is disappointed.
  have h₂ : u a₂ 0 < M 0 := by
    obtain ⟨a, ha, h'⟩ := h 0 (s 0)
    have : a = a₂ := heq _ _ ha (Bool.eq_not.2 fun h₁ => (heq a s ha h₁ ▸ h').not_ge (hs 0))
    rwa [← this]
  have h₁ : u a₁ 1 < M 1 := by
    obtain ⟨a, ha, h'⟩ := h 1 (s 1)
    have : a = a₁ := heq _ _ (Bool.eq_not.2 fun h₀ => (heq a s h₀ ha ▸ h').not_ge (hs 1)) ha
    rwa [← this]
  have h₃ : u a₁ 0 < M 0 ∨ u a₃ 0 < M 0 := by
    obtain ⟨a, ha, h'⟩ := h 0 (!s 0)
    by_cases hc : a 1 = s 1
    · exact .inl ((heq a a₁ ha hc) ▸ h')
    · exact .inr ((heq a a₃ ha (Bool.eq_not.2 hc)) ▸ h')
  have h₄ : u a₂ 1 < M 1 ∨ u a₃ 1 < M 1 := by
    obtain ⟨a, ha, h'⟩ := h 1 (!s 1)
    by_cases hc : a 0 = s 0
    · exact .inl ((heq a a₂ hc ha) ▸ h')
    · exact .inr ((heq a a₃ (Bool.eq_not.2 hc) ha) ▸ h')
  have hs' : goal u M s = s := goal_eq_self_iff.2 hs
  have settle₃ : ∃ b, goal u M b = b ∧
      Relation.ReflTransGen (Moves (A := fun _ => Bool) (goal u M)) a₃ b := by
    by_cases h₅ : u a₃ 0 < M 0
    · rcases h₄ with h₆ | h₆
      · exact ⟨s, hs', .head (hmove a₃ a₂ (.inr h₅) (.inl rfl))
          (.single (hmove a₂ s (.inl rfl) (.inr h₆)))⟩
      · exact ⟨s, hs', .single (hmove a₃ s (.inr h₅) (.inr h₆))⟩
    · by_cases h₆ : u a₃ 1 < M 1
      · exact ⟨s, hs', .head (hmove a₃ a₁ (.inl rfl) (.inr h₆))
          (.single (hmove a₁ s (.inr (h₃.resolve_right h₅)) (.inl rfl)))⟩
      · refine ⟨a₃, goal_eq_self_iff.2 fun i => ?_, .refl⟩
        fin_cases i
        · exact not_lt.1 h₅
        · exact not_lt.1 h₆
  intro a
  by_cases h₅ : a 0 = s 0 <;> by_cases h₆ : a 1 = s 1
  · exact ⟨s, hs', heq a s h₅ h₆ ▸ .refl⟩
  · obtain rfl : a = a₂ := heq _ _ h₅ (Bool.eq_not.2 h₆)
    rcases h₄ with h₇ | h₇
    · exact ⟨s, hs', .single (hmove a₂ s (.inl rfl) (.inr h₇))⟩
    · obtain ⟨b, hb, h₈⟩ := settle₃
      exact ⟨b, hb, .head (hmove a₂ a₃ (.inr h₂) (.inl rfl)) h₈⟩
  · obtain rfl : a = a₁ := heq _ _ (Bool.eq_not.2 h₅) h₆
    rcases h₃ with h₇ | h₇
    · exact ⟨s, hs', .single (hmove a₁ s (.inr h₇) (.inl rfl))⟩
    · obtain ⟨b, hb, h₈⟩ := settle₃
      exact ⟨b, hb, .head (hmove a₁ a₃ (.inl rfl) (.inr h₁)) h₈⟩
  · obtain rfl : a = a₃ := heq _ _ (Bool.eq_not.2 h₅) (Bool.eq_not.2 h₆)
    exact settle₃

/-- **The rule of Bush and Mosteller settles.** Suppose that no payoff is equal to the aspiration
level. If the players can settle, then after `t` rounds, the strategies are close to a profile in
which everybody gets more than the aspiration level. The probability of the opposite goes to zero
exponentially. By `canSettle_of_low` and `canSettle_of_high`, this contains the cases of the
reference.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), Propositions
165 and 166(a), which are due to Izquierdo, Izquierdo, Gotts & Polhill (2007). -/
theorem exists_far_le_goal (hM : ∀ a i, u a i ≠ M i) (hl : ∀ i, l i ∈ Set.Ioo (0 : ℝ) 1)
    (h : CanSettle (A := fun _ => Bool) (goal u M)) :
    ∃ C q : ℝ, 0 < q ∧ q < 1 ∧ ∀ (x : N → MixedStrategy Bool) (t : ℕ), ∀ δ > 0, δ ≤ 1 →
      eventWeight (law (A := fun _ => Bool) (goal u M) (speed u M l) x t)
        {y | ∀ a, (∀ i, M i < u a i) → ¬Close δ a y} ≤ C * q ^ t / √δ := by
  have := exists_far_le (A := fun _ => Bool) h (speed_mem_Ioo hM hl)
  simpa only [goal_eq_self_iff, fun (a : N → Bool) i => (hM a i).symm.le_iff_lt] using this

/-- If the first strategies use all actions of a profile in which everybody gets more than the
aspiration level, then the players settle there with a positive probability.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), Propositions
165 and 166(a). -/
theorem exists_forall_le_close_goal (hM : ∀ a i, u a i ≠ M i)
    (hl : ∀ i, l i ∈ Set.Ioo (0 : ℝ) 1) (h : CanSettle (A := fun _ => Bool) (goal u M))
    (ha : ∀ i, M i < u a i) {x : N → MixedStrategy Bool} (hx : ∀ i, 0 < (x i).weights (a i)) :
    ∃ ε > 0, ∀ δ > 0, ∀ᶠ t in atTop, ε ≤
      eventWeight (law (A := fun _ => Bool) (goal u M) (speed u M l) x t) {y | Close δ a y} :=
  exists_forall_le_close (A := fun _ => Bool) h (speed_mem_Ioo hM hl)
    (goal_eq_self_iff.2 fun i => (ha i).le) hx

end BushMosteller

end

end GameTheoryLib.Reinforcement
