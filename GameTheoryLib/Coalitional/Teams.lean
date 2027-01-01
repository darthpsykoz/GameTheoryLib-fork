module

public import GameTheoryLib.Coalitional.CoalitionStructure
public import GameTheoryLib.Coalitional.NTU
public import Mathlib.Order.Interval.Set.OrdConnected

import Mathlib.Order.Preorder.Chain
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Order.Compact

/-!
# Teams along a line or in a hierarchy

If all coalitions can form, then it can happen that each way to split the players is unstable. But
often, only some coalitions make sense. Here the players stand in a line, and a coalition needs all
players between its members. Or the players form a hierarchy, and a *team* has a boss, and with each
member also all players between this member and the boss.

Then there is always a stable way to split the players into teams (`NTUGame.exists_teams`). No other
team can give more to all of its members. We find the payoffs from the bottom to the top: each
player gets the most that is possible as the boss of a team whose other members do not lose. This
also works for games without transferable utility.

Reference: Greenberg, *Coalition Structures*, in: *Handbook of Game Theory* 2 (1994), ch. 37, §6,
after Greenberg and Weber (1986) and Demange (1990).
Demange (2004) studies teams in a hierarchy.
-/

namespace GameTheoryLib

public section

open Finset

/-- A team with the boss `m`. All members are below `m`, and all players between a member and `m`
are members, too. -/
@[expose] def IsTeam {N : Type*} [PartialOrder N] (S : Finset N) (m : N) : Prop :=
  m ∈ S ∧ ∀ i ∈ S, i ≤ m ∧ ∀ k, i ≤ k → k ≤ m → k ∈ S

/-- A player alone is a team. -/
theorem isTeam_singleton {N : Type*} [PartialOrder N] (i : N) : IsTeam {i} i :=
  ⟨mem_singleton_self i, fun j hj => by
    rw [mem_singleton] at hj
    subst hj
    exact ⟨le_rfl, fun k h₁ h₂ => mem_singleton.2 (h₂.antisymm h₁)⟩⟩

/-- If the players stand in a line, then the teams are the *consecutive* coalitions.

Reference: Greenberg, *Coalition Structures* (1994), Definition 6.2. -/
theorem exists_isTeam_iff {N : Type*} [LinearOrder N] {S : Finset N} :
    (∃ m, IsTeam S m) ↔ S.Nonempty ∧ (S : Set N).OrdConnected := by
  constructor
  · rintro ⟨m, hm, h⟩
    refine ⟨⟨m, hm⟩, ⟨fun i hi j hj k hk => ?_⟩⟩
    exact (h i hi).2 k hk.1 (hk.2.trans (h j hj).1)
  · rintro ⟨hne, h⟩
    exact ⟨S.max' hne, S.max'_mem hne, fun i hi =>
      ⟨S.le_max' i hi, fun k h₁ h₂ => h.out hi (S.max'_mem hne) ⟨h₁, h₂⟩⟩⟩

namespace NTUGame

variable {N : Type*} [Finite N] [PartialOrder N] (V : NTUGame N)

/-- The best payoff of a boss `i`, if each other member `j` of the team gets at least `y j`. -/
private theorem exists_best (i : N) (y : N → ℝ) (hne : (V.feasible {i}).Nonempty)
    (hbdd : ∀ S, IsTeam S i → ∀ b : N → ℝ, ∃ K, ∀ z ∈ V.feasible S, (∀ j ∈ S, b j ≤ z j) →
      ∀ j ∈ S, z j ≤ K) :
    ∃ c : ℝ, ∃ S : Finset N, IsTeam S i ∧
      (∃ z ∈ V.feasible S, (∀ j ∈ S, j ≠ i → y j ≤ z j) ∧ z i = c) ∧
      ∀ T, IsTeam T i → ∀ z ∈ V.feasible T, (∀ j ∈ T, j ≠ i → y j ≤ z j) → z i ≤ c := by
  classical
  have := Fintype.ofFinite N
  let A (S : Finset N) : Set (N → ℝ) := {z | z ∈ V.feasible S ∧ ∀ j ∈ S, j ≠ i → y j ≤ z j}
  -- One team.
  have hone (S : Finset N) (hS : IsTeam S i) (hA : (A S).Nonempty) :
      ∃ z ∈ A S, ∀ z' ∈ A S, z' i ≤ z i := by
    obtain ⟨z₀, hz₀, hy₀⟩ := hA
    let b (j : N) : ℝ := if j = i then z₀ i else y j
    obtain ⟨K, hK⟩ := hbdd S hS b
    -- The payoffs of the players outside do not matter.
    let cut (z : N → ℝ) (j : N) : ℝ := if j ∈ S then z j else 0
    have hcut (z : N → ℝ) (hz : z ∈ A S) : cut z ∈ A S := by
      refine ⟨V.mem_of_le S z hz.1 _ fun j hj => by simp [cut, hj], fun j hj hji => ?_⟩
      simpa [cut, hj] using hz.2 j hj hji
    let B : Set (N → ℝ) := A S ∩ Set.Icc (fun j => if j ∈ S then b j else 0)
      fun j => if j ∈ S then K else 0
    have hB : IsCompact B := by
      refine isCompact_Icc.inter_left ?_
      simp only [A, Set.ofPred_and, Set.ofPred_forall]
      refine (V.isClosed_feasible S).inter ?_
      exact isClosed_iInter fun j => isClosed_iInter fun _ => isClosed_iInter fun _ =>
        isClosed_le continuous_const (continuous_apply j)
    have hmem (z : N → ℝ) (hz : z ∈ A S) (hi : z₀ i ≤ z i) : cut z ∈ B := by
      have hlow (j : N) (hj : j ∈ S) : b j ≤ z j := by
        by_cases hji : j = i
        · simpa [b, hji] using hi
        · simpa [b, hji] using hz.2 j hj hji
      refine ⟨hcut z hz, fun j => ?_, fun j => ?_⟩
      · by_cases hj : j ∈ S
        · simpa [cut, hj] using hlow j hj
        · simp [cut, hj]
      · by_cases hj : j ∈ S
        · simpa [cut, hj] using hK z hz.1 hlow j hj
        · simp [cut, hj]
    obtain ⟨z, hz, hmax⟩ := hB.exists_isMaxOn ⟨_, hmem z₀ ⟨hz₀, hy₀⟩ le_rfl⟩
      (continuous_apply i).continuousOn
    have hmax (z' : N → ℝ) (hz' : z' ∈ A S) (hi : z₀ i ≤ z' i) : z' i ≤ z i := by
      have := isMaxOn_iff.1 hmax _ (hmem z' hz' hi)
      simpa [cut, hS.1] using this
    refine ⟨z, hz.1, fun z' hz' => ?_⟩
    rcases le_total (z₀ i) (z' i) with h | h
    · exact hmax z' hz' h
    · exact h.trans (hmax z₀ ⟨hz₀, hy₀⟩ le_rfl)
  -- The best team.
  let F : Finset (Finset N) := {S | IsTeam S i ∧ (A S).Nonempty}
  have hex (S : Finset N) : ∃ c : ℝ, S ∈ F → (∃ z ∈ A S, z i = c) ∧ ∀ z ∈ A S, z i ≤ c := by
    by_cases hS : S ∈ F
    · obtain ⟨h₁, h₂⟩ := (mem_filter.1 hS).2
      obtain ⟨z, hz, h⟩ := hone S h₁ h₂
      exact ⟨z i, fun _ => ⟨⟨z, hz, rfl⟩, h⟩⟩
    · exact ⟨0, fun h => absurd h hS⟩
  choose c hc using hex
  have hF : F.Nonempty := by
    obtain ⟨z, hz⟩ := hne
    refine ⟨{i}, mem_filter.2 ⟨mem_univ _, isTeam_singleton i, z, hz, fun j hj hji => ?_⟩⟩
    exact absurd (mem_singleton.1 hj) hji
  obtain ⟨S, hS, hmax⟩ := F.exists_max_image c hF
  obtain ⟨⟨z, hz, hzc⟩, -⟩ := hc S hS
  refine ⟨c S, S, (mem_filter.1 hS).2.1, ⟨z, hz.1, hz.2, hzc⟩, fun T hT z hz hy => ?_⟩
  have hTF : T ∈ F := mem_filter.2 ⟨mem_univ _, hT, z, hz, hy⟩
  exact ((hc T hTF).2 z ⟨hz, hy⟩).trans (hmax T hTF)

/-- The payoffs from the bottom to the top of the hierarchy. -/
private theorem exists_payoffs (hne : ∀ i, (V.feasible {i}).Nonempty)
    (hbdd : ∀ S m, IsTeam S m → ∀ b : N → ℝ, ∃ K, ∀ z ∈ V.feasible S, (∀ j ∈ S, b j ≤ z j) →
      ∀ j ∈ S, z j ≤ K) :
    ∃ (x : N → ℝ) (S : N → Finset N), ∀ i, IsTeam (S i) i ∧ x ∈ V.feasible (S i) ∧
      ∀ T, IsTeam T i → ∀ z ∈ V.feasible T, (∀ j ∈ T, j ≠ i → x j ≤ z j) → z i ≤ x i := by
  classical
  have hstep := fun i y => V.exists_best i y (hne i) fun S hS => hbdd S i hS
  choose c S hS hz hmax using hstep
  let g (i : N) (f : ∀ j, j < i → ℝ) (j : N) : ℝ := if h : j < i then f j h else 0
  let x : N → ℝ := (wellFounded_lt (α := N)).fix fun i f => c i (g i f)
  have hx (i : N) : x i = c i (g i fun j _ => x j) := WellFounded.fix_eq _ _ i
  have hg (i : N) (T : Finset N) (hT : IsTeam T i) (j : N) (hj : j ∈ T) (hji : j ≠ i) :
      g i (fun j _ => x j) j = x j := dite_eq_left (((hT.2 j hj).1).lt_of_ne hji)
  refine ⟨x, fun i => S i (g i fun j _ => x j), fun i => ⟨hS _ _, ?_, fun T hT z hz' hy => ?_⟩⟩
  · obtain ⟨z, h₁, h₂, h₃⟩ := hz i (g i fun j _ => x j)
    refine V.mem_of_le _ z h₁ x fun j hj => ?_
    by_cases hji : j = i
    · rw [hji, h₃, hx i]
    · rw [← hg i _ (hS _ _) j hj hji]
      exact h₂ j hj hji
  · rw [hx i]
    refine hmax i _ T hT z hz' fun j hj hji => ?_
    rw [hg i T hT j hj hji]
    exact hy j hj hji

/-- **Stable teams in a hierarchy.** Let the players above each player form a chain, as in a tree
with a root, or as in a line. Then there are payoffs `x` such that no team can give more to all of
its members. Also, all players can be split into teams that can reach `x`. The same payoffs work for
each part `R` of the players that contains all players below its members.

Each player can reach something alone, and a team cannot give arbitrarily much to a member if the
other payoffs have a lower bound.

Reference: Greenberg, *Coalition Structures* (1994), Theorem 6.3, for hierarchies and not only for
a line. -/
theorem exists_teams (hchain : ∀ i j k : N, i ≤ j → i ≤ k → j ≤ k ∨ k ≤ j)
    (hne : ∀ i, (V.feasible {i}).Nonempty)
    (hbdd : ∀ S m, IsTeam S m → ∀ b : N → ℝ, ∃ K, ∀ z ∈ V.feasible S, (∀ j ∈ S, b j ≤ z j) →
      ∀ j ∈ S, z j ≤ K) :
    ∃ x : N → ℝ, (∀ S m, IsTeam S m → ∀ z ∈ V.feasible S, ∃ i ∈ S, z i ≤ x i) ∧
      ∀ [DecidableEq N] (R : Finset N), (∀ i ∈ R, ∀ j, j ≤ i → j ∈ R) →
        ∃ P : Finpartition R, ∀ B ∈ P.parts, (∃ m, IsTeam B m) ∧ x ∈ V.feasible B := by
  obtain ⟨x, S, h⟩ := V.exists_payoffs hne hbdd
  refine ⟨x, fun T m hT z hz => ?_, fun {_} R hR => ?_⟩
  · by_contra! hlt
    exact ((h m).2.2 T hT z hz fun j hj _ => (hlt j hj).le).not_gt (hlt m hT.1)
  -- Take the team of a highest player away, and go on.
  have key (n : ℕ) : ∀ R : Finset N, #R = n → (∀ i ∈ R, S i ⊆ R) →
      ∃ P : Finpartition R, ∀ B ∈ P.parts, (∃ m, IsTeam B m) ∧ x ∈ V.feasible B := by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro R hn hR
      rcases R.eq_empty_or_nonempty with rfl | hne
      · exact ⟨Finpartition.empty _, fun B hB => absurd hB (by simp)⟩
      obtain ⟨m, hm, hmax⟩ := R.exists_maximal hne
      have hSm := (h m).1
      have hsub := hR m hm
      have hlt : #(R \ S m) < n := by
        rw [← hn]
        exact card_lt_card (sdiff_ssubset hsub ⟨m, hSm.1⟩)
      obtain ⟨P, hP⟩ := ih _ hlt (R \ S m) rfl fun i hi j hj => by
        obtain ⟨hiR, hiS⟩ := mem_sdiff.1 hi
        refine mem_sdiff.2 ⟨hR i hiR hj, fun hjm => ?_⟩
        rcases hchain j i m (((h i).1.2 j hj).1) ((hSm.2 j hjm).1) with h₁ | h₁
        · exact hiS ((hSm.2 j hjm).2 i ((h i).1.2 j hj).1 h₁)
        · exact hiS ((hmax hiR h₁).antisymm h₁ ▸ hSm.1)
      refine ⟨P.extend (b := S m) (c := R) (ne_empty_of_mem hSm.1) sdiff_disjoint
        (sdiff_union_of_subset hsub), fun B hB => ?_⟩
      simp only [Finpartition.extend_parts, mem_insert] at hB
      rcases hB with rfl | hB
      · exact ⟨⟨m, hSm⟩, (h m).2.1⟩
      · exact hP B hB
  exact key _ R rfl fun i hi j hj => hR i hi j (((h i).1.2 j hj).1)

end NTUGame

namespace CoalitionalGame

variable {N : Type*} [Fintype N] [DecidableEq N] {G : CoalitionalGame N ℝ}

omit [Fintype N] in
private theorem sum_parts (x : N → ℝ) {S : Finset N} (Q : Finpartition S) :
    ∑ B ∈ Q.parts, ∑ i ∈ B, x i = ∑ i ∈ S, x i := by
  conv_rhs => rw [← Q.biUnion_parts]
  exact (sum_biUnion Q.disjoint).symm

/-- **Stable teams with transferable utility.** Let the players above each player form a chain. If
each coalition is worth at most as much as its parts in some partition into teams, then some
coalition structure has a nonempty core, and all of its coalitions are teams.

Reference: Greenberg, *Coalition Structures* (1994), Theorem 6.3, for hierarchies and not only for
a line. -/
theorem exists_coreFor_nonempty [PartialOrder N]
    (hchain : ∀ i j k : N, i ≤ j → i ≤ k → j ≤ k ∨ k ≤ j)
    (hG : ∀ S : Finset N, ∃ P : Finpartition S, (∀ B ∈ P.parts, ∃ m, IsTeam B m) ∧
      G.worth S ≤ ∑ B ∈ P.parts, G.worth B) :
    ∃ P : Finpartition (univ : Finset N), (∀ B ∈ P.parts, ∃ m, IsTeam B m) ∧
      (G.coreFor P).Nonempty := by
  obtain ⟨x, hx, hP⟩ := G.toNTUGame.exists_teams hchain
    (fun i => ⟨fun _ => G.worth {i}, by simp [toNTUGame]⟩) fun S m _ b => by
      refine ⟨G.worth S - ∑ j ∈ S, b j + ∑ j ∈ S, |b j|, fun z hz hb j hj => ?_⟩
      have hz : ∑ i ∈ S, z i ≤ G.worth S := hz
      have h₁ : z j - b j ≤ ∑ i ∈ S, (z i - b i) :=
        single_le_sum (f := fun i => z i - b i) (fun i hi => sub_nonneg.2 (hb i hi)) hj
      have h₂ : |b j| ≤ ∑ i ∈ S, |b i| :=
        single_le_sum (f := fun i => |b i|) (fun i _ => abs_nonneg _) hj
      rw [sum_sub_distrib] at h₁
      linarith [le_abs_self (b j)]
  -- A team cannot be worth more than its payoffs, since its members could share the rest.
  have hteam (S : Finset N) (m : N) (hS : IsTeam S m) : G.worth S ≤ ∑ i ∈ S, x i := by
    by_contra! hlt
    have hcard : 0 < (#S : ℝ) := Nat.cast_pos.2 (card_pos.2 ⟨m, hS.1⟩)
    obtain ⟨i, _, hi⟩ := hx S m hS (fun i => x i + (G.worth S - ∑ i ∈ S, x i) / #S) (by
      change ∑ i ∈ S, (x i + (G.worth S - ∑ i ∈ S, x i) / #S) ≤ G.worth S
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hcard.ne']
      linarith)
    linarith [div_pos (sub_pos.2 hlt) hcard]
  obtain ⟨P, hP⟩ := hP univ fun _ _ _ _ => mem_univ _
  refine ⟨P, fun B hB => (hP B hB).1, x, fun B hB => ?_, fun S => ?_⟩
  · obtain ⟨⟨m, hm⟩, h⟩ := hP B hB
    exact le_antisymm h (hteam B m hm)
  · obtain ⟨Q, hQ, hle⟩ := hG S
    refine hle.trans ((sum_le_sum fun B hB => ?_).trans_eq (sum_parts x Q))
    obtain ⟨m, hm⟩ := hQ B hB
    exact hteam B m hm

/-- **Consecutive games.** Let the players stand in a line. If only consecutive coalitions create
worth, then some coalition structure has a nonempty core, and all of its coalitions are consecutive.

Reference: Greenberg, *Coalition Structures* (1994), Theorem 6.3, with transferable utility. -/
theorem exists_coreFor_nonempty_of_consecutive [LinearOrder N]
    (hG : ∀ S : Finset N, ∃ P : Finpartition S, (∀ B ∈ P.parts, (B : Set N).OrdConnected) ∧
      G.worth S ≤ ∑ B ∈ P.parts, G.worth B) :
    ∃ P : Finpartition (univ : Finset N), (∀ B ∈ P.parts, (B : Set N).OrdConnected) ∧
      (G.coreFor P).Nonempty := by
  obtain ⟨P, hP, h⟩ := G.exists_coreFor_nonempty (fun _ j k _ _ => le_total j k) fun S => by
    obtain ⟨P, hP, h⟩ := hG S
    exact ⟨P, fun B hB => exists_isTeam_iff.2 ⟨P.nonempty_of_mem_parts hB, hP B hB⟩, h⟩
  exact ⟨P, fun B hB => (exists_isTeam_iff.1 (hP B hB)).2, h⟩

end CoalitionalGame

end

end GameTheoryLib
