module

public import GameTheoryLib.Dynamic.InfiniteGame

import GameTheoryLib.MathlibExtras.InjectiveChoice
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Data.Nat.Nth

/-!
# Infinite games in which no player can always win

Some assumption on the target is necessary for Gale and Stewart's theorem. If both players move
infinitely often, then the axiom of choice gives a target such that no strategy of either player
always wins.

There are as many strategies as real numbers, and each strategy allows as many sequences. So we can
choose a sequence for each strategy of each player, such that all these sequences are different. The
target consists of the sequences for the strategies of the second player.
-/

namespace GameTheoryLib.InfiniteGame

public section

open Cardinal Function MathlibExtras

variable {P : Type*} {T : Set ℕ}

/-- There are at least as many outcomes as real numbers, also if one strategy is fixed. -/
private theorem continuum_le_mk_follows [Nontrivial P] (hT : Tᶜ.Infinite) (s : Strategy P) :
    𝔠 ≤ #{p | Follows T s p} := by
  classical
  obtain ⟨x, y, hxy⟩ := exists_pair_ne P
  let b (c : ℕ → Bool) : Strategy P := fun h =>
    if c (Nat.count (· ∈ Tᶜ) h.length) then x else y
  have hb (c : ℕ → Bool) (k : ℕ) :
      play T s (b c) (Nat.nth (· ∈ Tᶜ) k) = if c k then x else y := by
    rw [follows_play_right _ (Nat.nth_mem_of_infinite (p := (· ∈ Tᶜ)) hT k)]
    simp only [b, length_history, Nat.count_nth_of_infinite (p := (· ∈ Tᶜ)) hT]
  have hinj : Injective fun c => (⟨play T s (b c), follows_play_left⟩ : {p | Follows T s p}) := by
    intro c d h
    funext k
    have h' := congrFun (congrArg Subtype.val h) (Nat.nth (· ∈ Tᶜ) k)
    simp only [hb] at h'
    cases hc : c k <;> cases hd : d k <;> simp_all
  have h := lift_mk_le_lift_mk_of_injective hinj
  rwa [mk_arrow, mk_bool, mk_nat, lift_two, lift_aleph0, two_power_aleph0, lift_continuum,
    continuum_le_lift] at h

private theorem mk_strategy_le [Countable P] : #(Strategy P) ≤ 𝔠 := by
  rw [mk_arrow, lift_id, lift_id]
  calc #P ^ #(List P) ≤ 𝔠 ^ #(List P) :=
        power_le_power_right ((mk_le_aleph0 (α := P)).trans aleph0_le_continuum)
    _ ≤ 𝔠 ^ ℵ₀ := power_le_power_left continuum_ne_zero mk_le_aleph0
    _ = 𝔠 := continuum_power_aleph0

/-- **Some infinite games are not determined.** If both players move infinitely often, then there is
a target such that the first player cannot always reach it and the second player cannot always avoid
it. The proof uses the axiom of choice.

Reference: Mycielski, *Games with perfect information*, in: Handbook of Game Theory 1 (1992),
Proposition 3.1, after Gale & Stewart (1953). -/
theorem exists_not_canForce [Countable P] [Nontrivial P] (hT : T.Infinite) (hT' : Tᶜ.Infinite) :
    ∃ X : Set (ℕ → P), ¬ CanForce T X ∧ ¬ CanForce Tᶜ Xᶜ := by
  let S : Strategy P ⊕ Strategy P → Set (ℕ → P) :=
    Sum.elim (fun a => {p | Follows T a p}) fun b => {p | Follows Tᶜ b p}
  have hle : #(Strategy P ⊕ Strategy P) ≤ 𝔠 := by
    rw [← add_def]
    exact add_le_of_le aleph0_le_continuum mk_strategy_le mk_strategy_le
  obtain ⟨f, hf, hS⟩ := exists_injective_forall_mem (S := S) fun i => hle.trans <| by
    cases i
    · exact continuum_le_mk_follows hT' _
    · exact continuum_le_mk_follows (by rwa [compl_compl]) _
  refine ⟨Set.range (f ∘ .inr), fun ⟨a, ha⟩ => ?_, fun ⟨b, hb⟩ => ?_⟩
  · obtain ⟨b, h⟩ := ha _ (hS (.inl a))
    exact Sum.inr_ne_inl (hf h)
  · exact hb _ (hS (.inr b)) ⟨b, rfl⟩

end

end GameTheoryLib.InfiniteGame
