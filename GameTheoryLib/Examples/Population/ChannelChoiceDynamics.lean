module

public import GameTheoryLib.Examples.NormalForm.ChannelChoice
public import GameTheoryLib.Population.PlayersAttraction

import Mathlib.Tactic.NormNum

/-!
# Users who learn which channel to use

Several users share some channels. In a time slot, each user chooses one channel, and a user is
successful if nobody else chooses the same channel. The users change their mixed strategies by the
replicator dynamics.

An assignment is a strict equilibrium if and only if there is exactly one user on each channel
(`isStrictNashEquilibrium_iff`). So these are the only profiles that attract all paths that start
close to them (`isAsymptoticallyStable_iff`). In particular, let the number of users and the number
of channels be different. Then no profile attracts all paths that start close to it
(`not_isAsymptoticallyStable`), although there are equilibria.

- With fewer users than channels, a user can change to another free channel and loses nothing.
- With more users than channels, some users are never successful. They lose nothing if they change.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), §9.3, for
the game. The results on the dynamics are our own.
-/

namespace GameTheoryLib.Examples.ChannelChoice

open Convexity Function StrategicGame

public section

variable {N C : Type*} [Fintype N] [DecidableEq N] [DecidableEq C]

private theorem payoff_eq_one {p : N → C} {i : N} (h : ∀ j, j ≠ i → p j ≠ p i) :
    (channelGame N C).payoff p i = 1 :=
  ite_eq_left h

private theorem payoff_eq_zero {p : N → C} {i j : N} (hj : j ≠ i) (h : p j = p i) :
    (channelGame N C).payoff p i = 0 :=
  ite_eq_right fun h' => h' j hj h

private theorem payoff_mem (p : N → C) (i : N) :
    (channelGame N C).payoff p i ∈ Set.Icc (0 : ℝ) 1 := by
  change (if ∀ j, j ≠ i → p j ≠ p i then (1 : ℝ) else 0) ∈ _
  split_ifs <;> constructor <;> norm_num

/-- **Strict equilibria.** With at least one user and at least two channels, an assignment is a
strict equilibrium if and only if there is exactly one user on each channel. -/
theorem isStrictNashEquilibrium_iff [Nonempty N] [Nontrivial C] {p : N → C} :
    (channelGame N C).IsStrictNashEquilibrium p ↔ Bijective p := by
  have hdev (i : N) (c : C) : deviate (G := channelGame N C) p i c = update p i c := rfl
  constructor
  · intro h
    refine ⟨fun i j hij => ?_, fun c => ?_⟩
    · -- A user who is not alone has the payoff zero, and no deviation gives less.
      by_contra hne
      obtain ⟨c, hc⟩ := exists_ne (p i)
      have h₁ := h i c hc
      rw [payoff_eq_zero (Ne.symm hne) hij.symm] at h₁
      exact h₁.not_ge (payoff_mem _ i).1
    · -- Nobody loses by a change to a free channel.
      by_contra! hc
      obtain ⟨i⟩ := ‹Nonempty N›
      have h₁ := h i c (hc i).symm
      rw [hdev, payoff_eq_one (p := update p i c) fun j hj => by
        rw [update_of_ne hj, update_self]
        exact hc j] at h₁
      exact h₁.not_ge (payoff_mem _ i).2
  · rintro ⟨hinj, hsurj⟩ i c hc
    obtain ⟨j, rfl⟩ := hsurj c
    have hji : j ≠ i := fun h => hc (h ▸ rfl)
    rw [hdev, payoff_eq_zero (p := update p i (p j)) hji (by rw [update_of_ne hji, update_self]),
      payoff_eq_one fun k hk h => hk (hinj h)]
    exact one_pos

/-- **Which profiles attract the users?** With at least one user and at least two channels, a mixed
profile is asymptotically stable for the replicator dynamics if and only if it puts exactly one user
on each channel. -/
theorem isAsymptoticallyStable_iff [Nonempty N] [Finite C] [Nontrivial C]
    {μ : N → MixedStrategy C} : (channelGame N C).IsAsymptoticallyStable μ ↔
      ∃ p : N → C, Bijective p ∧ μ = fun i => .single (p i) := by
  have : ∀ i, Finite ((channelGame N C).strategy i) := fun _ => inferInstanceAs (Finite C)
  exact StrategicGame.isAsymptoticallyStable_iff.trans
    (exists_congr fun p => and_congr_left' isStrictNashEquilibrium_iff)

/-- If the number of users is not the number of channels, then no profile attracts all paths of the
replicator dynamics that start close to it. -/
theorem not_isAsymptoticallyStable [Nonempty N] [Fintype C] [Nontrivial C]
    (h : Fintype.card N ≠ Fintype.card C) (μ : N → MixedStrategy C) :
    ¬(channelGame N C).IsAsymptoticallyStable μ := fun hμ =>
  have ⟨_, hp, _⟩ := isAsymptoticallyStable_iff.1 hμ
  h (Fintype.card_of_bijective hp)

end

end GameTheoryLib.Examples.ChannelChoice
