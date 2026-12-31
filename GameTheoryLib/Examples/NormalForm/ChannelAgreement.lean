module

public import GameTheoryLib.Examples.NormalForm.ChannelChoice
public import GameTheoryLib.Examples.NormalForm.SharedChannels
public import GameTheoryLib.NormalForm.Potential.StrongCongestion

import Mathlib.Tactic.Linarith

/-!
# No group of users can agree on better channels

In `ChannelChoice`, a user is successful if nobody else uses the same channel. In `SharedChannels`,
a channel costs more if it has more users. In both cases, each user chooses one channel. So every
pure equilibrium is a strong equilibrium: also a group of users that talk to each other cannot
improve the result for all its members (`isStrongEquilibrium_channelGame_iff`,
`isStrongEquilibrium_sharedChannels_iff`).

Compare Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), Example 34,
which has two users who send or wait.
-/

namespace GameTheoryLib.Examples.ChannelAgreement

public section

open Finset Function StrategicGame ChannelChoice

variable {N C : Type*} [Fintype N] [DecidableEq N] [DecidableEq C]

/-- The game of `ChannelChoice` as a congestion game. A user who is alone has the cost `-1`. -/
private def alone (N C : Type*) : CongestionGame N C ℝ where
  strategy _ := C
  resources _ c := {c}
  cost _ k := if k ≤ 1 then -1 else 0

private theorem payoff_alone (p : N → C) (i : N) :
    (alone N C).toStrategicGame.payoff p i = (channelGame N C).payoff p i := by
  have h : (∑ j, if p i = p j then 1 else 0) ≤ 1 ↔ ∀ j, j ≠ i → p j ≠ p i := by
    rw [← add_sum_erase _ _ (mem_univ i)]
    simp only [ite_true, add_le_iff_nonpos_right, nonpos_iff_eq_zero, sum_eq_zero_iff, mem_erase,
      mem_univ, and_true, ite_eq_right_iff, one_ne_zero, imp_false]
    exact forall₂_congr fun j _ => ne_comm
  change -(alone N C).playerCost p i = if ∀ j, j ≠ i → p j ≠ p i then 1 else 0
  simp only [CongestionGame.playerCost, CongestionGame.load, alone, sum_singleton, mem_singleton,
    @eq_comm _ (p i)] at h ⊢
  simp only [h]
  split_ifs <;> simp

/-- **Channels for one user.** The strong equilibria are the choices in which all users are alone or
all channels are used. They are the same as the pure Nash equilibria. -/
theorem isStrongEquilibrium_channelGame_iff {p : N → C} :
    (channelGame N C).IsStrongEquilibrium p ↔ Injective p ∨ Surjective p := by
  rw [← isNashEquilibrium_pure_iff]
  refine ⟨fun h => h.isNashEquilibrium, fun h => ?_⟩
  have h₁ : (alone N C).toStrategicGame.IsNashEquilibrium p := fun i c =>
    (payoff_alone _ i).trans_le ((h i c).trans_eq (payoff_alone p i).symm)
  have h₂ : (alone N C).toStrategicGame.IsStrongEquilibrium p :=
    CongestionGame.isStrongEquilibrium_of_isNashEquilibrium (fun _ c => ⟨c, rfl⟩)
      (fun _ k l hkl => by
        simp only [alone]
        split_ifs <;> first | omega | norm_num) h₁
  intro S hS q hq
  obtain ⟨i, hi, hle⟩ := h₂ S hS q hq
  exact ⟨i, hi, (payoff_alone q i).symm.trans_le (hle.trans_eq (payoff_alone p i))⟩

/-- **Channels for several users.** If a channel does not get cheaper with more users, then each
pure Nash equilibrium is strong. -/
theorem isStrongEquilibrium_sharedChannels_iff {q : C → ℝ} {w : ℝ} (hw : 0 ≤ w) {σ : N → C} :
    (SharedChannels.game N q w).IsStrongEquilibrium σ ↔
      (SharedChannels.game N q w).IsNashEquilibrium σ :=
  CongestionGame.isStrongEquilibrium_iff (G := SharedChannels.congestion N q w)
    (fun _ c => ⟨c, rfl⟩) fun _ k l hkl => by
      have : (k : ℝ) ≤ l := by exact_mod_cast hkl
      exact add_le_add_right (mul_le_mul_of_nonneg_left this hw) _

end

end GameTheoryLib.Examples.ChannelAgreement
