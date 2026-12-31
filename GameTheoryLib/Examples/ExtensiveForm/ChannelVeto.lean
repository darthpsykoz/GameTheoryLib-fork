module

public import GameTheoryLib.ExtensiveForm.VetoCore
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Powerset

/-!
# Four users strike out channels

There are five channels, `0` to `4`. Four users strike out one channel each. Then they all use the
last channel.

- If the users are sincere and take turns in the order `0, 1, 2, 3`, then channel `2` is left.
- If they look ahead in the same order, then the outcome is channel `1`.
- If they work together, then the outcomes of the strong equilibria are exactly these two channels.
  This holds in each order in which each user has one turn.

The preferences are from the source. There, the users are voters, and the channels are candidates.

Reference: Moulin, *Social Choice*, in *Handbook of Game Theory* 2 (1994), §3.3.
-/

namespace GameTheoryLib.Examples.ChannelVeto

public section

/-- The value of each channel (column) for each user (row). -/
@[expose]
def value : Fin 4 → Fin 5 → ℕ :=
  ![![4, 2, 3, 1, 0],
    ![0, 2, 1, 4, 3],
    ![1, 4, 3, 0, 2],
    ![0, 1, 4, 2, 3]]

/-- No user has a tie. -/
theorem value_injective (i : Fin 4) : Function.Injective (value i) := by
  revert i
  decide

/-- Sincere users leave channel `2`. -/
theorem sincere : VetoLeaves value [0, 1, 2, 3] Finset.univ {2} :=
  ⟨4, by decide, by decide, 0, by decide, by decide, 3, by decide, by decide, 1, by decide,
    by decide, Finset.ext (by decide)⟩

/-- If the users look ahead, then channel `1` is the only outcome. -/
theorem isResult_iff (a : Fin 5) :
    (vetoRules [0, 1, 2, 3] Finset.univ (by decide)).IsResult value a ↔ a = 1 := by
  rw [isResult_vetoRules_iff value_injective (by decide)]
  have h : VetoLeaves value [3, 2, 1, 0] Finset.univ {1} :=
    ⟨0, by decide, by decide, 3, by decide, by decide, 2, by decide, by decide, 4, by decide,
      by decide, Finset.ext (by decide)⟩
  exact ⟨fun ha => Finset.singleton_injective (ha.unique value_injective h), fun ha => ha ▸ h⟩

/-- If each user strikes out one channel, then the channels `1` and `2` form the veto core. -/
theorem mem_vetoCore_iff (a : Fin 5) : a ∈ vetoCore value (fun _ => 1) ↔ a = 1 ∨ a = 2 := by
  revert a
  simp only [vetoCore, Set.mem_ofPred_eq]
  decide +kernel

/-- **Working together.** Let each user have one turn, in any order. Then the outcomes of the strong
equilibria are the channels `1` and `2`. -/
theorem exists_isStrongEquilibrium_iff {σ : List (Fin 4)} (hσ : ∀ i, σ.count i = 1)
    (h : σ.length < (Finset.univ : Finset (Fin 5)).card) (a : Fin 5) :
    (∃ p, (vetoRules σ Finset.univ h).IsStrongEquilibrium value p ∧
      (vetoRules σ Finset.univ h).outcome p = a) ↔ a = 1 ∨ a = 2 := by
  have hlen : σ.length = 4 := by
    have := Multiset.sum_count_eq_card (s := Finset.univ) (m := (σ : Multiset (Fin 4)))
      fun i _ => Finset.mem_univ i
    simpa [hσ] using this.symm
  rw [GameTheoryLib.exists_isStrongEquilibrium_iff value_injective (by rw [hlen]; rfl),
    ← mem_vetoCore_iff, funext hσ]

end

end GameTheoryLib.Examples.ChannelVeto
