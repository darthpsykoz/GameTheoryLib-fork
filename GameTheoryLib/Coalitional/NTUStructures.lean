module

public import GameTheoryLib.Coalitional.NTU
public import Mathlib.Order.Partition.Finpartition

import Mathlib.Tactic.Linarith
import Mathlib.Topology.Order.Compact

/-!
# Several coalitions side by side

The players can form one large coalition, or several coalitions that work side by side. Here the
coalitions cannot transfer utility. Payoffs are efficient if no structure of coalitions makes a
player better off and nobody worse off. They are stable if some structure can reach them and no
coalition can give more to all of its members. The core contains the stable payoffs that all players
together can reach.

In a balanced game, all players together can reach everything that other structures can reach. So
there, the stable payoffs are the core.
-/

namespace GameTheoryLib.NTUGame

public section

open Finset

variable {N : Type*} {V : NTUGame N}

/-- Two disjoint coalitions can merge and still reach the same payoffs. -/
@[expose]
def IsSuperadditive [DecidableEq N] (V : NTUGame N) : Prop :=
  ∀ R T : Finset N, R.Nonempty → T.Nonempty → Disjoint R T →
    V.feasible R ∩ V.feasible T ⊆ V.feasible (R ∪ T)

variable [Fintype N] [DecidableEq N] {x y : N → ℝ}

/-- The payoffs that the players can reach if they form the coalitions of `P`. -/
@[expose]
def feasibleFor (V : NTUGame N) (P : Finpartition (univ : Finset N)) : Set (N → ℝ) :=
  {x | ∀ S ∈ P.parts, x ∈ V.feasible S}

/-- Payoffs are efficient if some structure can reach them, and no structure can reach other payoffs
that are at least as good for all players.

Reference: Kurz, *Game Theory and Public Economics*, in: *Handbook of Game Theory*, vol. 2 (1994),
§2.3. -/
@[expose]
def IsEfficient (V : NTUGame N) (x : N → ℝ) : Prop :=
  (∃ P, x ∈ V.feasibleFor P) ∧ ∀ P, ∀ y ∈ V.feasibleFor P, x ≤ y → y = x

/-- A structure is universally efficient if it can reach all efficient payoffs.

Reference: Kurz, *Game Theory and Public Economics*, in: *Handbook of Game Theory*, vol. 2 (1994),
§2.3. -/
@[expose]
def IsUniversallyEfficient (V : NTUGame N) (P : Finpartition (univ : Finset N)) : Prop :=
  ∀ x, V.IsEfficient x → x ∈ V.feasibleFor P

/-- Payoffs are stable if some structure can reach them, and no coalition can improve on them.

Reference: Kurz, *Game Theory and Public Economics*, in: *Handbook of Game Theory*, vol. 2 (1994),
§2.3, where they are called C-stable. -/
@[expose]
def IsStable (V : NTUGame N) (x : N → ℝ) : Prop :=
  (∃ P, x ∈ V.feasibleFor P) ∧ V.IsUnimprovable x

/-- The structure with only one coalition. -/
@[expose]
def grand (N : Type*) [Fintype N] [DecidableEq N] [Nonempty N] : Finpartition (univ : Finset N) :=
  .indiscrete univ_nonempty.ne_empty

/-- In the structure with one coalition, all players decide together. -/
@[simp]
theorem feasibleFor_grand [Nonempty N] : V.feasibleFor (grand N) = V.feasible univ := by
  ext x
  simp [feasibleFor, grand]

/-- Payoffs in the core are stable. -/
theorem isStable_of_mem_core [Nonempty N] (h : x ∈ V.core) : V.IsStable x :=
  ⟨⟨grand N, (feasibleFor_grand (V := V)).symm ▸ h.1⟩, h.2⟩

/-- The structure with a coalition and all other players. -/
private theorem exists_finpartition_pair {R T : Finset N} (hR : R.Nonempty) (hT : T.Nonempty)
    (h : Disjoint R T) (hRT : R ∪ T = univ) :
    ∃ P : Finpartition (univ : Finset N), P.parts = {R, T} := by
  refine ⟨.ofExistsUnique {R, T} (fun _ _ => subset_univ _) (fun i _ => ?_) ?_, rfl⟩
  · rcases mem_union.mp (hRT ▸ mem_univ i) with hi | hi
    · refine ⟨R, by simp [hi], ?_⟩
      rintro S ⟨hS, hiS⟩
      rcases mem_insert.mp hS with rfl | hS
      · rfl
      · exact absurd (mem_singleton.mp hS ▸ hiS) (disjoint_left.mp h hi)
    · refine ⟨T, by simp [hi], ?_⟩
      rintro S ⟨hS, hiS⟩
      rcases mem_insert.mp hS with rfl | hS
      · exact absurd hi (disjoint_left.mp h hiS)
      · exact mem_singleton.mp hS
  · simp [hR.ne_empty.symm, hT.ne_empty.symm]

/-- Two coalitions can be all the coalitions of a structure. -/
theorem exists_feasibleFor_eq_inter {R T : Finset N} (hR : R.Nonempty) (hT : T.Nonempty)
    (h : Disjoint R T) (hRT : R ∪ T = univ) :
    ∃ P, V.feasibleFor P = V.feasible R ∩ V.feasible T := by
  obtain ⟨P, hP⟩ := exists_finpartition_pair hR hT h hRT
  exact ⟨P, by ext; simp [feasibleFor, hP]⟩

/-- In a balanced game, all players together can reach everything that a structure can reach. -/
theorem IsBalanced.feasibleFor_subset (h : V.IsBalanced) (P : Finpartition (univ : Finset N)) :
    V.feasibleFor P ⊆ V.feasible univ := by
  intro x hx
  refine h (fun S => if S ∈ P.parts then 1 else 0) ⟨fun S => ?_, fun i => ?_⟩ x fun S _ hS => ?_
  · split_ifs <;> norm_num
  · obtain ⟨S, ⟨hS, hiS⟩, hu⟩ := P.existsUnique_mem (mem_univ i)
    rw [sum_eq_single S]
    · simp [hS]
    · intro T hT hne
      exact ite_eq_right fun h' => hne (hu T ⟨h', (mem_filter.mp hT).2⟩)
    · exact fun h' => absurd (mem_filter.mpr ⟨mem_univ S, hiS⟩) h'
  · exact hx S (by_contra fun h' => hS (ite_eq_right h'))

/-- In a balanced game, the stable payoffs are the core.

Reference: Kurz, *Game Theory and Public Economics*, in: *Handbook of Game Theory*, vol. 2 (1994),
§2.3, remarks (2) and (3). -/
theorem IsBalanced.isStable_iff [Nonempty N] (h : V.IsBalanced) :
    V.IsStable x ↔ x ∈ V.core :=
  ⟨fun ⟨⟨P, hP⟩, hx⟩ => ⟨h.feasibleFor_subset P hP, hx⟩, isStable_of_mem_core⟩

/-- In a balanced game, the structure with one coalition is universally efficient. -/
theorem IsBalanced.isUniversallyEfficient [Nonempty N] (h : V.IsBalanced) :
    V.IsUniversallyEfficient (grand N) := fun _ ⟨⟨P, hP⟩, _⟩ =>
  (feasibleFor_grand (V := V)).symm ▸ h.feasibleFor_subset P hP

/-- If the payoffs of each player are bounded, then some efficient payoffs are at least as good as
given payoffs that a structure can reach. -/
theorem exists_isEfficient_ge {b : N → ℝ} (hb : ∀ P, ∀ y ∈ V.feasibleFor P, y ≤ b)
    {P : Finpartition (univ : Finset N)} (hx : x ∈ V.feasibleFor P) :
    ∃ y, V.IsEfficient y ∧ x ≤ y := by
  have hclosed : IsClosed (⋃ P, V.feasibleFor P) := isClosed_iUnion_of_finite fun P => by
    simp only [feasibleFor, Set.ofPred_forall]
    exact isClosed_iInter fun S => isClosed_iInter fun _ => V.isClosed_feasible S
  have hK : IsCompact (Set.Icc x b ∩ ⋃ P, V.feasibleFor P) := isCompact_Icc.inter_right hclosed
  obtain ⟨y, ⟨⟨hxy, hyb⟩, hy⟩, hmax⟩ := hK.exists_isMaxOn
    ⟨x, ⟨le_rfl, hb P x hx⟩, Set.mem_iUnion.mpr ⟨P, hx⟩⟩
    (continuous_finsetSum univ fun i _ => continuous_apply i).continuousOn
  refine ⟨y, ⟨Set.mem_iUnion.mp hy, fun Q z hz hyz => ?_⟩, hxy⟩
  have h₁ : ∑ i, z i ≤ ∑ i, y i :=
    hmax ⟨⟨hxy.trans hyz, hb Q z hz⟩, Set.mem_iUnion.mpr ⟨Q, hz⟩⟩
  have h₂ := (sum_eq_sum_iff_of_le fun i _ => hyz i).mp
    (le_antisymm (sum_le_sum fun i _ => hyz i) h₁)
  exact funext fun i => (h₂ i (mem_univ i)).symm

end

end GameTheoryLib.NTUGame
