module

public import GameTheoryLib.Repeated.Finite.Defs

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Credible plans for a fixed number of rounds

The same game is played `T` times. A plan is subgame perfect if it is still an equilibrium after
each possible history, also after a history that contradicts the plan. So the players really want to
carry out all threats.

* To check a plan, it is enough to know the total payoff that each player gets from now on, and to
  look at one deviation (`isSubgamePerfectFor_of_value`).
* If all equilibria of the stage game give the same payoffs, then a subgame-perfect plan plays an
  equilibrium of the stage game in each round and after each history
  (`IsSubgamePerfectFor.isNashEquilibrium_action`). No threat is credible then.
-/

namespace GameTheoryLib

public section

variable {N : Type*}

/-- What the plan `σ` for `T` rounds prescribes for the remaining rounds after the history `h`. -/
@[expose]
def StrategicGame.resume (S : StrategicGame N ℝ) {T : ℕ} (σ : (S.finitelyRepeated T).Profile)
    {t : ℕ} (h : Fin t → S.Profile) : (S.finitelyRepeated (T - t)).Profile :=
  (S.repeated 0 le_rfl zero_lt_one).continuation σ h

variable [DecidableEq N]

/-- The plan `σ` for `T` rounds is still an equilibrium in the remaining rounds after each history.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), Definition 2.1.3, for
finitely many rounds. -/
@[expose]
def StrategicGame.IsSubgamePerfectFor (S : StrategicGame N ℝ) (T : ℕ)
    (σ : (S.finitelyRepeated T).Profile) : Prop :=
  ∀ t < T, ∀ h : Fin t → S.Profile, (S.finitelyRepeated (T - t)).IsNashEquilibrium (S.resume σ h)

namespace FinitelyRepeated

open StrategicGame

variable {S : StrategicGame N ℝ} {T : ℕ}

/-- The history `h`, and then the rounds `z`. -/
private def joined {A : Type*} {t : ℕ} (h : Fin t → A) (z : ℕ → A) (s : ℕ) : A :=
  if hs : s < t then h ⟨s, hs⟩ else z (s - t)

private theorem joined_fin {A : Type*} {t : ℕ} (h : Fin t → A) (z : ℕ → A) :
    (fun k : Fin t => joined h z k) = h := funext fun k => dite_eq_left k.2

private theorem joined_add {A : Type*} {t : ℕ} (h : Fin t → A) (z : ℕ → A) (n : ℕ) :
    joined h z (t + n) = z n := by
  simp [joined]

private theorem append_eq {A : Type*} {t n : ℕ} (h : Fin t → A) (z : ℕ → A) :
    Fin.append h (fun k : Fin n => z k) = fun k : Fin (t + n) => joined h z k := by
  funext k
  cases k using Fin.addCases with
  | left k => simp [joined]
  | right k => simp [joined]

omit [DecidableEq N] in
/-- After `h`, every round is played as the plan prescribes after all earlier rounds. -/
private theorem play_resume (σ : (S.finitelyRepeated T).Profile) {t : ℕ}
    (h : Fin t → S.Profile) (n : ℕ) :
    S.play (S.resume σ h) n =
      fun i => σ i (t + n) fun k => joined h (S.play (S.resume σ h)) k := by
  rw [← append_eq]
  exact play_eq _ n

private theorem play_deviate_resume (σ : (S.finitelyRepeated T).Profile) {t : ℕ}
    (h : Fin t → S.Profile) (i : N) (τ : (S.finitelyRepeated (T - t)).strategy i) (n : ℕ) :
    S.play (deviate (S.resume σ h) i τ) n =
      deviate (fun j => σ j (t + n) fun k => joined h (S.play (deviate (S.resume σ h) i τ)) k) i
        (τ n fun k => S.play (deviate (S.resume σ h) i τ) k) := by
  rw [← append_eq]
  exact play_deviate _ i τ n

/-- **How to check a plan.** Let `W t h i` be a number for each history `h` of `t` rounds and each
player `i`. If all follow the plan, then it is the payoff of the next round plus the number after
this round. If only player `i` deviates in the next round, then this sum is not larger. At the end,
the number is zero. Then the plan is subgame perfect. -/
theorem isSubgamePerfectFor_of_value {σ : (S.finitelyRepeated T).Profile}
    (W : ∀ t : ℕ, (Fin t → S.Profile) → N → ℝ) (hend : ∀ t, T ≤ t → ∀ h i, W t h i = 0)
    (hplay : ∀ t < T, ∀ (h : Fin (t + 1) → S.Profile) (i : N),
      (h (Fin.last t) = fun j => σ j t fun k => h k.castSucc) →
        W t (fun k => h k.castSucc) i = S.payoff (h (Fin.last t)) i + W (t + 1) h i)
    (hdev : ∀ t < T, ∀ (h : Fin (t + 1) → S.Profile) (i : N) (b : S.strategy i),
      h (Fin.last t) = deviate (fun j => σ j t fun k => h k.castSucc) i b →
        S.payoff (h (Fin.last t)) i + W (t + 1) h i ≤ W t (fun k => h k.castSucc) i) :
    S.IsSubgamePerfectFor T σ := by
  intro t ht h i τ
  rw [payoff_eq, payoff_eq]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  set z := S.play (S.resume σ h)
  set z' := S.play (deviate (S.resume σ h) i τ)
  have h₁ : ∀ n ≤ T - t, ∑ s ∈ Finset.range n, S.payoff (z s) i +
      W (t + n) (fun k => joined h z k) i = W t h i := by
    intro n hn
    induction n with
    | zero => simpa using congrArg (fun h => W t h i) (joined_fin h z)
    | succ n ih =>
      have := hplay (t + n) (by omega) (fun k => joined h z k) i
        ((joined_add h z n).trans (play_resume σ h n))
      rw [← ih (by omega), Finset.sum_range_succ, add_assoc]
      refine congrArg _ (Eq.trans ?_ this.symm)
      exact congrArg (fun a => S.payoff a i + _) (joined_add h z n).symm
  have h₂ : ∀ n ≤ T - t, ∑ s ∈ Finset.range n, S.payoff (z' s) i +
      W (t + n) (fun k => joined h z' k) i ≤ W t h i := by
    intro n hn
    induction n with
    | zero => simpa using (congrArg (fun h => W t h i) (joined_fin h z')).le
    | succ n ih =>
      have := hdev (t + n) (by omega) (fun k => joined h z' k) i _
        ((joined_add h z' n).trans (play_deviate_resume σ h i τ n))
      refine le_trans ?_ (ih (by omega))
      rw [Finset.sum_range_succ, add_assoc]
      refine add_le_add_right (le_trans (le_of_eq ?_) this) _
      exact congrArg (fun a => S.payoff a i + _) (joined_add h z' n).symm
  have h₃ := h₁ _ le_rfl
  have h₄ := h₂ _ le_rfl
  rw [hend _ (by omega), add_zero] at h₃ h₄
  exact h₄.trans_eq h₃.symm

/-- A subgame-perfect plan is an equilibrium. -/
theorem IsSubgamePerfectFor.isNashEquilibrium {σ : (S.finitelyRepeated T).Profile}
    (hσ : S.IsSubgamePerfectFor T σ) : (S.finitelyRepeated T).IsNashEquilibrium σ := by
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · intro i τ
    simp [payoff_eq]
  · have h := hσ 0 hT Fin.elim0
    have hc : S.resume σ Fin.elim0 = σ := by
      funext i n k
      simp only [resume, RepeatedGame.continuation]
      have : ∀ (a : ℕ) (ha : a = n) (q : Fin a → S.Profile), (∀ j, q j = k (j.cast ha)) →
          σ i a q = σ i n k := by
        rintro a rfl q hq
        exact congrArg _ (funext hq)
      refine this (0 + n) (Nat.zero_add n) _ fun j => ?_
      rw [Fin.elim0_append]
      rfl
    rw [hc] at h
    exact h

/-- If all equilibria of the stage game give the same payoffs, then a subgame-perfect plan
prescribes an equilibrium of the stage game **after each history**. So nothing is gained by
repeating the game a fixed number of times.

Compare Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011),
Proposition 90, which is about all equilibria and needs more about the stage game. -/
theorem IsSubgamePerfectFor.isNashEquilibrium_action {σ : (S.finitelyRepeated T).Profile}
    (hS : ∀ a b, S.IsNashEquilibrium a → S.IsNashEquilibrium b → S.payoff a = S.payoff b)
    (hσ : S.IsSubgamePerfectFor T σ) {t : ℕ} (ht : t < T) (h : Fin t → S.Profile) :
    S.IsNashEquilibrium fun i => σ i t h := by
  obtain ⟨n, hn⟩ : ∃ n, t + n + 1 = T := ⟨T - t - 1, by omega⟩
  induction n using Nat.strong_induction_on generalizing t with
  | _ n ih =>
  have hlater (s : ℕ) (hs : t < s) (hsT : s < T) (h' : Fin s → S.Profile) :
      S.IsNashEquilibrium fun i => σ i s h' := ih (T - s - 1) (by omega) hsT h' (by omega)
  intro i b
  -- Player `i` deviates now and follows the plan later.
  let τ : (S.finitelyRepeated (T - t)).strategy i := fun r k =>
    if r = 0 then b else S.resume σ h i r k
  have key := hσ t ht h i τ
  rw [payoff_eq, payoff_eq, div_le_div_iff_of_pos_right (Nat.cast_pos.2 (by omega))] at key
  set z := S.play (S.resume σ h) with hz
  set z' := S.play (deviate (S.resume σ h) i τ) with hz'
  have hz₀ : z 0 = fun j => σ j t h := by
    rw [hz, play_resume]
    funext j
    exact congrArg (σ j t) (joined_fin h _)
  have hz₀' : z' 0 = deviate (fun j => σ j t h) i b := by
    rw [hz', play_deviate_resume]
    change deviate (fun j => σ j t _) i b = _
    rw [joined_fin]
  have hz₁ (r : ℕ) (hr : r + 1 < T - t) : S.IsNashEquilibrium (z (r + 1)) := by
    rw [hz, play_resume]
    exact hlater _ (by omega) (by omega) _
  have hz₁' (r : ℕ) (hr : r + 1 < T - t) : S.IsNashEquilibrium (z' (r + 1)) := by
    have : z' (r + 1) = fun j => σ j (t + (r + 1)) fun k => joined h z' k := by
      rw [← append_eq, hz', play_deviate]
      exact Function.update_eq_self_iff.2 rfl
    rw [this]
    exact hlater _ (by omega) (by omega) _
  obtain ⟨m, hm⟩ : ∃ m, T - t = m + 1 := ⟨n, by omega⟩
  rw [hm, Finset.sum_range_succ', Finset.sum_range_succ', hz₀, hz₀',
    Finset.sum_congr rfl fun r hr => congrFun (hS _ _
      (hz₁' r (by rw [Finset.mem_range] at hr; omega))
      (hz₁ r (by rw [Finset.mem_range] at hr; omega))) i] at key
  exact le_of_add_le_add_left key

end FinitelyRepeated

end

end GameTheoryLib
