module

public import GameTheoryLib.Repeated.Finite.SubgamePerfect

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Simple plans for a fixed number of rounds

A simple plan consists of paths of play. There is one main path and one punishment path for each
player. If player `j` alone leaves the current path, then the punishment path of `j` starts in the
next round. This also holds if the players already follow a punishment path.

In a game with a fixed number of rounds, a punishment has to depend on the number of rounds that are
left. So a path is given for each possible number of rounds. To check the plan, it is enough to look
at one deviation from each path (`exists_isSubgamePerfectFor_of_deters`).

The same idea for the infinite game is in `GameTheoryLib.Repeated.Discounted.PenalCodes`.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), §2.6, for the infinite
game.
-/

namespace GameTheoryLib.FinitelyRepeated

public section

open StrategicGame

variable {N : Type*} [DecidableEq N] {S : StrategicGame N ℝ} {T : ℕ}

/-- No player gains by one deviation. Here `P none n` is the main path for `n` rounds, and
`P (some j) n` is the punishment path of player `j` for `n` rounds. In each path, each round and for
each player, the payoff of one deviation and the following punishment is not larger than the payoff
in the rest of the path. -/
@[expose] def Deters (P : Option N → ℕ → ℕ → S.Profile) : Prop :=
  ∀ k n, ∀ t < n, ∀ i b, S.payoff (deviate (P k n t) i b) i +
    ∑ s ∈ Finset.range (n - t - 1), S.payoff (P (some i) (n - t - 1) s) i ≤
      ∑ s ∈ Finset.Ico t n, S.payoff (P k n s) i

section Machine

variable (P : Option N → ℕ → ℕ → S.Profile) (T : ℕ)

/-- The profile in round `t`, if the path `z.1` started in round `z.2`. -/
private def current (z : Option N × ℕ) (t : ℕ) : S.Profile := P z.1 (T - z.2) (t - z.2)

open Classical in
/-- The current path, and the round in which it started. -/
private noncomputable def state : ∀ t : ℕ, (Fin t → S.Profile) → Option N × ℕ
  | 0, _ => (none, 0)
  | t + 1, h =>
    let z := state t fun k => h k.castSucc
    if H : ∃ j, h (Fin.last t) ≠ current P T z t ∧
        ∃ b, h (Fin.last t) = deviate (current P T z t) j b
      then (some H.choose, t + 1) else z

variable {P T}

private theorem state_le {t : ℕ} (h : Fin t → S.Profile) : (state P T t h).2 ≤ t := by
  induction t with
  | zero => exact le_rfl
  | succ t ih =>
    simp only [state]
    split_ifs
    · exact le_rfl
    · exact (ih _).trans t.le_succ

private theorem state_of_eq {t : ℕ} {h : Fin (t + 1) → S.Profile}
    (heq : h (Fin.last t) = current P T (state P T t fun k => h k.castSucc) t) :
    state P T (t + 1) h = state P T t fun k => h k.castSucc := by
  simp only [state]
  exact dite_eq_right fun ⟨_, hne, _⟩ => hne heq

private theorem state_of_deviate {t : ℕ} {h : Fin (t + 1) → S.Profile} {i : N} {b : S.strategy i}
    (hne : h (Fin.last t) ≠ current P T (state P T t fun k => h k.castSucc) t)
    (hb : h (Fin.last t) = deviate (current P T (state P T t fun k => h k.castSucc) t) i b) :
    state P T (t + 1) h = (some i, t + 1) := by
  have H : ∃ j, h (Fin.last t) ≠ current P T (state P T t fun k => h k.castSucc) t ∧
      ∃ b, h (Fin.last t) = deviate (current P T (state P T t fun k => h k.castSucc) t) j b :=
    ⟨i, hne, b, hb⟩
  simp only [state]
  rw [dite_eq_left H]
  obtain ⟨-, b', hb'⟩ := H.choose_spec
  refine congrArg (fun j => (some j, t + 1)) ?_
  by_contra hij
  apply hne
  rw [hb]
  funext j
  by_cases hj : j = i
  · subst hj
    exact (congrFun hb j).symm.trans ((congrFun hb' j).trans (deviate_of_ne _ _ (Ne.symm hij)))
  · exact deviate_of_ne _ _ hj

end Machine

/-- **Simple plans are credible.** If no player gains by one deviation from one of the paths, then
some subgame-perfect plan for `T` rounds leads to the main path. -/
theorem exists_isSubgamePerfectFor_of_deters {P : Option N → ℕ → ℕ → S.Profile} (hP : Deters P)
    (T : ℕ) : ∃ σ, S.IsSubgamePerfectFor T σ ∧ ∀ t, S.play σ t = P none T t := by
  let σ : (S.finitelyRepeated T).Profile := fun i t h => current P T (state P T t h) t i
  let W (t : ℕ) (h : Fin t → S.Profile) (i : N) : ℝ :=
    ∑ s ∈ Finset.Ico (t - (state P T t h).2) (T - (state P T t h).2),
      S.payoff (P (state P T t h).1 (T - (state P T t h).2) s) i
  have hsplit {t : ℕ} (ht : t < T) {z : Option N × ℕ} (hz : z.2 ≤ t) (i : N) :
      ∑ s ∈ Finset.Ico (t - z.2) (T - z.2), S.payoff (P z.1 (T - z.2) s) i =
        S.payoff (current P T z t) i +
          ∑ s ∈ Finset.Ico (t + 1 - z.2) (T - z.2), S.payoff (P z.1 (T - z.2) s) i := by
    rw [Finset.sum_eq_sum_Ico_succ_bot (by omega), show t - z.2 + 1 = t + 1 - z.2 by omega]
    rfl
  refine ⟨σ, isSubgamePerfectFor_of_value W (fun t ht h i => ?_) (fun t ht h i hh => ?_)
    fun t ht h i b hh => ?_, fun t => ?_⟩
  · exact Finset.sum_eq_zero fun s hs => by
      rw [Finset.mem_Ico] at hs
      omega
  · have hh : h (Fin.last t) = current P T (state P T t fun k => h k.castSucc) t := hh
    simp only [W, state_of_eq hh]
    rw [hsplit ht (state_le _), hh]
  · have hh : h (Fin.last t) =
      deviate (current P T (state P T t fun k => h k.castSucc) t) i b := hh
    by_cases hne : h (Fin.last t) = current P T (state P T t fun k => h k.castSucc) t
    · simp only [W, state_of_eq hne]
      rw [hsplit ht (state_le _), hne]
    · simp only [W, state_of_deviate hne hh]
      have hz := state_le (P := P) (T := T) fun k : Fin t => h k.castSucc
      generalize (state P T t fun k => h k.castSucc) = z at *
      have := hP z.1 (T - z.2) (t - z.2) (by omega) i b
      rw [show T - z.2 - (t - z.2) - 1 = T - (t + 1) by omega] at this
      rw [Nat.sub_self, hh, ← Finset.range_eq_Ico]
      exact this
  · have hstate : ∀ t, state P T t (fun k => P none T k) = (none, 0) := by
      intro t
      induction t with
      | zero => rfl
      | succ t ih =>
        have := state_of_eq (P := P) (T := T) (h := fun k : Fin (t + 1) => P none T k) (by
          simp only [Fin.val_castSucc, Fin.val_last, ih, current, Nat.sub_zero])
        rw [this]
        exact ih
    induction t using Nat.strong_induction_on with
    | _ t ih =>
      rw [play_eq]
      have : (fun k : Fin t => S.play σ k) = fun k : Fin t => P none T k :=
        funext fun k => ih k k.2
      rw [this]
      simp only [σ, hstate, current, Nat.sub_zero]

end

end GameTheoryLib.FinitelyRepeated
