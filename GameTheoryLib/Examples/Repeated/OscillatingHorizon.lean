module

public import GameTheoryLib.Repeated.Finite.RenegotiationLimit

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Renegotiation can lose payoffs

Two games that are played `T` times, where the players renegotiate in each round.

In the first game, three equilibria of the stage game divide the payoffs in different ways. With two
rounds, the best outcome is possible in the first round, because these equilibria are rewards and
punishments in the last round. But then there is only one possible outcome for two rounds. So with
three rounds, there is nothing to threaten with in the first round. This repeats for more rounds.
The average payoffs converge to `(5, 5)`, but `(7, 7)` is feasible.

In the second game, each player has a favorite equilibrium that gives `4`. The vector `(4, 4)` is
feasible, although no actions give it.
-/

namespace GameTheoryLib.Examples.OscillatingHorizon

@[expose] public section

open StrategicGame Filter Topology

/-- The payoff for the own action and the action of the other player.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), Figure 4.6.4. -/
def reward : Fin 4 → Fin 4 → ℕ :=
  ![![0, 2, 0, 8], ![4, 0, 0, 0], ![0, 0, 3, 0], ![0, 0, 0, 7]]

/-- The first game. Both players read their payoffs from the same table. -/
def game : StrategicGame Bool ℝ where
  strategy _ := Fin 4
  payoff s i := reward (s i) (s !i)

/-- The payoffs of the three equilibria of the stage game. -/
def lot : Fin 3 → Bool → ℕ :=
  ![fun i => if i then 4 else 2, fun _ => 3, fun i => if i then 2 else 4]

private theorem payoff_deviate (s : game.Profile) (i : Bool) (b : Fin 4) :
    game.payoff (deviate s i b) i = reward b (s !i) := by
  cases i <;> rfl

private theorem isNash_iff (s : Bool → Fin 4) :
    game.IsNashEquilibrium s ↔ ∀ i b, reward b (s !i) ≤ reward (s i) (s !i) := by
  refine forall₂_congr fun i b => ?_
  rw [show game.payoff (deviate s i b) i = _ from payoff_deviate s i b]
  exact Nat.cast_le

private theorem sums_one :
    undominated (game.decomposable {0}) = Set.range fun k i => (lot k i : ℝ) := by
  have h₁ : game.decomposable {0} = Set.range fun k i => (lot k i : ℝ) := by
    rw [decomposable_singleton]
    ext v
    constructor
    · rintro ⟨a, ha, rfl⟩
      have h₁ : ∀ x y : Fin 4, (∀ b, reward b y ≤ reward x y) → (∀ b, reward b x ≤ reward y x) →
          ∃ k, lot k false = reward x y ∧ lot k true = reward y x := by decide
      have ha := (isNash_iff a).1 ha
      obtain ⟨k, hk₁, hk₂⟩ := h₁ (a false) (a true) (ha false) (ha true)
      refine ⟨k, funext fun i => ?_⟩
      rw [add_zero]
      cases i
      exacts [congrArg Nat.cast hk₁, congrArg Nat.cast hk₂]
    · rintro ⟨k, rfl⟩
      have h₂ : ∀ k, ∃ x y : Fin 4, (∀ b, reward b y ≤ reward x y) ∧
          (∀ b, reward b x ≤ reward y x) ∧ lot k false = reward x y ∧ lot k true = reward y x := by
        decide
      obtain ⟨x, y, hx, hy, h₃, h₄⟩ := h₂ k
      refine ⟨fun i => if i then y else x, (isNash_iff _).2 fun i => ?_, funext fun i => ?_⟩
      · cases i
        exacts [hx, hy]
      · rw [add_zero]
        cases i
        exacts [congrArg Nat.cast h₃, congrArg Nat.cast h₄]
  rw [h₁]
  refine Set.Subset.antisymm (fun v hv => hv.1) ?_
  rintro _ ⟨k, rfl⟩
  refine ⟨⟨k, rfl⟩, ?_⟩
  rintro _ ⟨k', rfl⟩ h
  have h₃ : ∀ k k', ¬(lot k false < lot k' false ∧ lot k true < lot k' true) := by decide
  exact h₃ k k' ⟨Nat.cast_lt.1 (h false), Nat.cast_lt.1 (h true)⟩

/-- What follows after the actions `x` and `y`, where `3` is the right action. -/
private def later (x y : Fin 4) : Fin 3 := if x ≠ 3 then 0 else if y ≠ 3 then 2 else 1

private theorem sums_two :
    undominated (game.decomposable (Set.range fun k i => (lot k i : ℝ))) = {fun _ => 10} := by
  have hmem : (fun _ => 10) ∈ game.decomposable (Set.range fun k i => (lot k i : ℝ)) := by
    -- Both players take the last action. The one who deviates gets the smaller part later.
    refine ⟨fun _ => (3 : Fin 4), fun b i => (lot (later (b false) (b true)) i : ℝ),
      fun b => ⟨_, rfl⟩, ?_, fun i x => ?_⟩
    · funext i
      have h : ∀ i, reward 3 3 + lot (later 3 3) i = 10 := by decide
      change (10 : ℝ) = (reward 3 3 : ℝ) + lot (later 3 3) i
      exact_mod_cast (h i).symm
    · change Fin 4 at x
      have h : ∀ x : Fin 4, reward x 3 + lot (later x 3) false ≤ 10 ∧
          reward x 3 + lot (later 3 x) true ≤ 10 := by decide
      cases i
      · change (reward x 3 : ℝ) + lot (later x 3) false ≤ 10
        exact_mod_cast (h x).1
      · change (reward x 3 : ℝ) + lot (later 3 x) true ≤ 10
        exact_mod_cast (h x).2
  have hle (v : Bool → ℝ) (hv : v ∈ game.decomposable (Set.range fun k i => (lot k i : ℝ))) :
      (v false < 10 ∧ v true < 10) ∨ v = fun _ => 10 := by
    obtain ⟨a, γ, hγ, rfl, h⟩ := hv
    obtain ⟨k, hk⟩ := hγ a
    have hk : γ a = fun i => (lot k i : ℝ) := hk.symm
    have h₂ (b) (i : Bool) : (2 : ℝ) ≤ γ b i := by
      obtain ⟨k', hk'⟩ := hγ b
      have h₃ : ∀ k i, 2 ≤ lot k i := by decide
      rw [← hk']
      change (2 : ℝ) ≤ (lot k' i : ℝ)
      exact_mod_cast h₃ k' i
    have h₄ (i : Bool) (x : Fin 4) : reward x (a !i) + 2 ≤ reward (a i) (a !i) + lot k i := by
      have h₅ := h i x
      rw [payoff_deviate, hk] at h₅
      have h₆ := (add_le_add_right (h₂ (deviate a i x) i) _).trans h₅
      change (reward x (a !i) : ℝ) + 2 ≤ (reward (a i) (a !i) : ℝ) + lot k i at h₆
      exact_mod_cast h₆
    have h₇ : ∀ (x y : Fin 4) (k : Fin 3), (∀ b, reward b y + 2 ≤ reward x y + lot k false) →
        (∀ b, reward b x + 2 ≤ reward y x + lot k true) →
          (reward x y + lot k false < 10 ∧ reward y x + lot k true < 10) ∨
            (reward x y + lot k false = 10 ∧ reward y x + lot k true = 10) := by decide
    rw [hk]
    rcases h₇ (a false) (a true) k (h₄ false) (h₄ true) with ⟨h₈, h₉⟩ | ⟨h₈, h₉⟩
    · left
      constructor
      · change (reward (a false) (a true) : ℝ) + lot k false < 10
        exact_mod_cast h₈
      · change (reward (a true) (a false) : ℝ) + lot k true < 10
        exact_mod_cast h₉
    · right
      funext i
      cases i
      · change (reward (a false) (a true) : ℝ) + lot k false = 10
        exact_mod_cast h₈
      · change (reward (a true) (a false) : ℝ) + lot k true = 10
        exact_mod_cast h₉
  refine Set.Subset.antisymm (fun v hv => ?_) ?_
  · rcases hle v hv.1 with h | h
    · refine absurd (fun i => ?_) (hv.2 _ hmem)
      cases i
      exacts [h.1, h.2]
    · exact h
  · rintro _ rfl
    refine ⟨hmem, fun w hw H => ?_⟩
    rcases hle w hw with h | h
    · exact (H false).not_gt h.1
    · rw [h] at H
      exact (H false).false

/-- **The payoffs oscillate.** For an even number of rounds, only `5` per round is possible for both
players. For an odd number of rounds, the three equilibria of the stage game are possible in the
first round.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), (4.6.1) and (4.6.2). -/
theorem renegotiationSums_eq (t : ℕ) :
    game.renegotiationSums (2 * t) = {fun _ => 10 * (t : ℝ)} ∧
      game.renegotiationSums (2 * t + 1) =
        Set.range fun (k : Fin 3) i => 10 * (t : ℝ) + lot k i := by
  have hodd (t : ℕ) (h : game.renegotiationSums (2 * t) = {fun _ => 10 * (t : ℝ)}) :
      game.renegotiationSums (2 * t + 1) =
        Set.range fun (k : Fin 3) i => 10 * (t : ℝ) + lot k i := by
    have h₁ : ({fun _ => 10 * (t : ℝ)} : Set (Bool → ℝ)) =
        (fun w => (fun _ => 10 * (t : ℝ)) + w) '' {0} := by simp
    rw [renegotiationSums, h, h₁, decomposable_add, undominated_add, sums_one, ← Set.range_comp]
    rfl
  induction t with
  | zero =>
    have h : game.renegotiationSums (2 * 0) = {fun _ => 10 * ((0 : ℕ) : ℝ)} := by
      simp only [Nat.cast_zero, mul_zero]
      rfl
    exact ⟨h, hodd 0 h⟩
  | succ t ih =>
    have h : game.renegotiationSums (2 * (t + 1)) = {fun _ => 10 * ((t + 1 : ℕ) : ℝ)} := by
      have h₁ : (Set.range fun (k : Fin 3) i => 10 * (t : ℝ) + lot k i) =
          (fun w => (fun _ : Bool => 10 * (t : ℝ)) + w) '' Set.range fun k i => (lot k i : ℝ) := by
        rw [← Set.range_comp]
        rfl
      rw [show 2 * (t + 1) = 2 * t + 1 + 1 by ring, renegotiationSums, ih.2, h₁, decomposable_add,
        undominated_add, sums_two, Set.image_singleton]
      congr 1
      funext i
      rw [Pi.add_apply]
      push_cast
      ring
    exact ⟨h, hodd _ h⟩

/-- For large `T`, the average payoffs converge to `(5, 5)`.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), Example 4.6.2. -/
theorem isRenegotiationLimit : game.IsRenegotiationLimit {fun _ => 5} := by
  have hdist (T : ℕ) (hT : 0 < T) (x : Bool → ℝ) (hx : x ∈ game.renegotiationPayoffs T) :
      dist x (fun _ => 5) ≤ 3 / T := by
    have hT' : (0 : ℝ) < T := Nat.cast_pos.2 hT
    obtain ⟨w, hw, rfl⟩ := hx
    refine (dist_pi_le_iff (by positivity)).2 fun i => ?_
    have h : |w i - 5 * T| ≤ 3 := by
      obtain ⟨t, rfl | rfl⟩ := Nat.even_or_odd' T
      · rw [(renegotiationSums_eq t).1] at hw
        rw [show w = _ from hw]
        push_cast
        norm_num [show 10 * (t : ℝ) - 5 * (2 * t) = 0 by ring]
      · rw [(renegotiationSums_eq t).2] at hw
        obtain ⟨k, rfl⟩ := hw
        have h₁ : ∀ k i, 2 ≤ lot k i ∧ lot k i ≤ 4 := by decide
        have h₂ : (2 : ℝ) ≤ lot k i := by exact_mod_cast (h₁ k i).1
        have h₃ : (lot k i : ℝ) ≤ 4 := by exact_mod_cast (h₁ k i).2
        push_cast
        rw [abs_le]
        constructor <;> linarith
    rw [Real.dist_eq, show w i / T - 5 = (w i - 5 * T) / T by field_simp, abs_div,
      abs_of_pos hT']
    gcongr
  have hne (T : ℕ) : (game.renegotiationPayoffs T).Nonempty := by
    refine Set.Nonempty.image _ ?_
    obtain ⟨t, rfl | rfl⟩ := Nat.even_or_odd' T
    · rw [(renegotiationSums_eq t).1]
      exact Set.singleton_nonempty _
    · rw [(renegotiationSums_eq t).2]
      exact Set.range_nonempty _
  have hlim : Tendsto (fun T : ℕ => ENNReal.ofReal (3 / T)) atTop (𝓝 0) := by
    have := ENNReal.tendsto_ofReal (tendsto_const_div_atTop_nhds_zero_nat 3)
    rwa [ENNReal.ofReal_zero] at this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_gt_atTop 0] with T hT
  refine Metric.hausdorffEDist_le_of_mem_edist (fun x hx => ⟨_, rfl, ?_⟩) ?_
  · rw [edist_dist]
    exact ENNReal.ofReal_le_ofReal (hdist T hT x hx)
  · rintro _ rfl
    obtain ⟨x, hx⟩ := hne T
    refine ⟨x, hx, ?_⟩
    rw [edist_comm, edist_dist]
    exact ENNReal.ofReal_le_ofReal (hdist T hT x hx)

/-- The limit is not efficient, because `7` is feasible for both players. -/
theorem seven_mem_feasiblePayoffs : (fun _ => 7) ∈ game.feasiblePayoffs := by
  refine subset_convexHull ℝ _ ⟨fun _ => (3 : Fin 4), ?_⟩
  funext i
  change ((reward 3 3 : ℕ) : ℝ) = 7
  norm_num [reward]

/-! ### Two favorite equilibria -/

/-- The payoff for the own action and the action of the other player in the second game.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), Figure 4.6.2. -/
def favorite : Fin 3 → Fin 3 → ℕ := ![![0, 4, 0], ![1, 0, 5], ![0, 3, 0]]

/-- The second game. -/
def favoriteGame : StrategicGame Bool ℝ where
  strategy _ := Fin 3
  payoff s i := favorite (s i) (s !i)

/-- In the second game, `4` is the best equilibrium payoff for each player. The vector `(4, 4)` is
feasible, because it is the middle between `(5, 3)` and `(3, 5)`. So Proposition 4.6.1 of the book
does not apply to this game, different from what the book says after the proof. -/
theorem favorites_feasible :
    (∀ i, ∃ e, favoriteGame.IsNashEquilibrium e ∧ favoriteGame.payoff e i = 4) ∧
      (∀ i e, favoriteGame.IsNashEquilibrium e → favoriteGame.payoff e i ≤ 4) ∧
        (fun _ => 4) ∈ favoriteGame.feasiblePayoffs := by
  have hiff (s : Bool → Fin 3) : favoriteGame.IsNashEquilibrium s ↔
      ∀ i b, favorite b (s !i) ≤ favorite (s i) (s !i) := by
    refine forall₂_congr fun i b => ?_
    have : favoriteGame.payoff (deviate (G := favoriteGame) s i b) i = favorite b (s !i) := by
      cases i <;> rfl
    rw [this]
    exact Nat.cast_le
  refine ⟨fun i => ⟨(fun j => if j = i then 0 else 1 : Bool → Fin 3), (hiff _).2 ?_, ?_⟩,
    fun i e he => ?_, ?_⟩
  · revert i
    decide
  · cases i <;> change ((favorite 0 1 : ℕ) : ℝ) = 4 <;> norm_num [favorite]
  · have h : ∀ x y : Fin 3, (∀ b, favorite b y ≤ favorite x y) →
        (∀ b, favorite b x ≤ favorite y x) → favorite x y ≤ 4 := by decide
    have he := (hiff e).1 he
    have h₁ : favorite (e i) (e !i) ≤ 4 := by
      cases i
      exacts [h _ _ (he false) (he true), h _ _ (he true) (he false)]
    change (favorite (e i) (e !i) : ℝ) ≤ 4
    exact_mod_cast h₁
  · have h₁ : favoriteGame.payoff (fun i => if i then 2 else 1 : Bool → Fin 3) ∈
        favoriteGame.feasiblePayoffs := subset_convexHull ℝ _ ⟨_, rfl⟩
    have h₂ : favoriteGame.payoff (fun i => if i then 1 else 2 : Bool → Fin 3) ∈
        favoriteGame.feasiblePayoffs := subset_convexHull ℝ _ ⟨_, rfl⟩
    have h₃ := convex_convexHull ℝ _ h₁ h₂ (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
    have h₄ : (fun _ => 4 : Bool → ℝ) =
        (1 / 2 : ℝ) • favoriteGame.payoff (fun i => if i then 2 else 1 : Bool → Fin 3) +
          (1 / 2 : ℝ) • favoriteGame.payoff (fun i => if i then 1 else 2 : Bool → Fin 3) := by
      funext i
      cases i
      · change (4 : ℝ) = 1 / 2 * (favorite 1 2 : ℕ) + 1 / 2 * (favorite 2 1 : ℕ)
        norm_num [favorite]
      · change (4 : ℝ) = 1 / 2 * (favorite 2 1 : ℕ) + 1 / 2 * (favorite 1 2 : ℕ)
        norm_num [favorite]
    rw [h₄]
    exact h₃

end

end GameTheoryLib.Examples.OscillatingHorizon
