module

public import GameTheoryLib.Coalitional.TotallyBalanced
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.Algebra.Ring.Real

import GameTheoryLib.Coalitional.Balanced
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Pi
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Order.Lattice

/-!
# Market games

Each player owns some amounts of goods, and can turn goods into money. The members of a coalition
can exchange their goods among themselves. The coalition is worth the largest amount of money that
its members can make in this way.

If the production functions are continuous and concave, then the game of the market is totally
balanced. Conversely, every totally balanced game comes from a market. In this market, the goods are
the working hours of the players. These are the theorems of Shapley and Shubik.
-/

namespace GameTheoryLib

open Set

public section

/-- A market with the players `N` and the goods `L`. The production functions are continuous and
concave.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Definitions 18.20 and 18.25. -/
structure Market (N L : Type*) where
  /-- The goods that each player owns. -/
  endowment : N → L → ℝ
  /-- The amounts of goods are not negative. -/
  endowment_nonneg : ∀ i, 0 ≤ endowment i
  /-- The money that a player makes from a bundle of goods. -/
  production : N → (L → ℝ) → ℝ
  /-- The production functions are continuous. -/
  continuousOn_production : ∀ i, ContinuousOn (production i) (Ici 0)
  /-- The production functions are concave. -/
  concaveOn_production : ∀ i, ConcaveOn ℝ (Ici 0) (production i)

namespace Market

variable {N L : Type*} (m : Market N L)

/-- The ways to share the goods of a coalition among its members. The other players are given
nothing.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Definition 18.21. -/
@[expose]
def allocations (S : Finset N) : Set (N → L → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ (∀ i ∉ S, x i = 0) ∧ ∑ i ∈ S, x i = ∑ i ∈ S, m.endowment i}

/-- The game of a market. A coalition is worth the largest amount of money that its members can make
after an exchange of their goods. See `isGreatest_worth_game` for the maximum.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), equation (18.66). -/
@[expose]
noncomputable def game : CoalitionalGame N ℝ where
  worth S := sSup ((fun x => ∑ i ∈ S, m.production i (x i)) '' m.allocations S)
  worth_empty := by
    have : (m.allocations ∅).Nonempty := ⟨0, fun _ => le_rfl, fun _ _ => rfl, by simp⟩
    simp [this.image_const]

variable {m} {S : Finset N}

theorem endowment_mem_allocations [DecidableEq N] :
    (fun i => if i ∈ S then m.endowment i else 0) ∈ m.allocations S := by
  refine ⟨fun i => ?_, fun i hi => ite_eq_right hi,
    Finset.sum_congr rfl fun i hi => ite_eq_left hi⟩
  dsimp only
  split_ifs
  exacts [m.endowment_nonneg i, le_rfl]

/-- The set of allocations is compact.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Theorem 18.22. -/
theorem isCompact_allocations (S : Finset N) : IsCompact (m.allocations S) := by
  refine (isCompact_Icc (a := (0 : N → L → ℝ))
    (b := fun _ => ∑ i ∈ S, m.endowment i)).of_isClosed_subset ?_ fun x hx => ⟨hx.1, fun i => ?_⟩
  · have h₁ : IsClosed {x : N → L → ℝ | ∀ i, 0 ≤ x i} := by
      rw [ofPred_forall]
      exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    have h₂ : IsClosed {x : N → L → ℝ | ∀ i ∉ S, x i = 0} := by
      simp only [ofPred_forall]
      exact isClosed_iInter fun i => isClosed_iInter fun _ =>
        isClosed_eq (continuous_apply i) continuous_const
    have h₃ : IsClosed {x : N → L → ℝ | ∑ i ∈ S, x i = ∑ i ∈ S, m.endowment i} :=
      isClosed_eq (continuous_finsetSum S fun i _ => continuous_apply i) continuous_const
    exact h₁.inter (h₂.inter h₃)
  · by_cases hi : i ∈ S
    · rw [← hx.2.2]
      exact Finset.single_le_sum (fun j _ => hx.1 j) hi
    · rw [hx.2.1 i hi]
      exact Finset.sum_nonneg fun j _ => m.endowment_nonneg j

/-- The maximum in the definition of the game is attained.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Theorem 18.23. -/
theorem isGreatest_worth_game (S : Finset N) : IsGreatest
    ((fun x => ∑ i ∈ S, m.production i (x i)) '' m.allocations S) (m.game.worth S) := by
  classical
  refine ((isCompact_allocations S).image_of_continuousOn ?_).isGreatest_sSup
    ⟨_, _, endowment_mem_allocations, rfl⟩
  exact continuousOn_finsetSum S fun i _ =>
    (m.continuousOn_production i).comp (continuous_apply i).continuousOn fun x hx => hx.1 i

/-- **The game of a market is totally balanced.**

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Theorem 18.31. -/
theorem isTotallyBalanced_game [Finite N] (m : Market N L) : m.game.IsTotallyBalanced := by
  classical
  let := Fintype.ofFinite N
  refine CoalitionalGame.isTotallyBalanced_iff.2 fun S => ?_
  -- In this game on all players, only the members of `S` matter.
  let G : CoalitionalGame N ℝ := ⟨fun R => m.game.worth (R ∩ S), by simp⟩
  obtain ⟨x, hx, hxR⟩ : G.core.Nonempty := by
    refine CoalitionalGame.core_nonempty_iff_isBalanced.2 fun w hw => ?_
    choose y hy hyw using fun R => (m.isGreatest_worth_game (R ∩ S)).1
    -- Each player works in all coalitions, for the time given by the weights.
    let z (i : N) : L → ℝ := ∑ R with i ∈ R, w R • y R i
    have hz : z ∈ m.allocations S := by
      refine ⟨fun i => Finset.sum_nonneg fun R _ => smul_nonneg (hw.nonneg R) ((hy R).1 i),
        fun i hi => Finset.sum_eq_zero fun R _ => ?_, ?_⟩
      · rw [(hy R).2.1 i fun h => hi (Finset.mem_inter.1 h).2, smul_zero]
      · have h (f : Finset N → N → L → ℝ) : ∑ i ∈ S, ∑ R with i ∈ R, w R • f R i =
            ∑ R, w R • ∑ i ∈ R ∩ S, f R i := by
          simp only [Finset.sum_filter, Finset.smul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun R _ => ?_
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_comm]
        rw [h y, Finset.sum_congr rfl fun R _ => by rw [(hy R).2.2], ← h fun _ => m.endowment]
        exact Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_smul, hw.sum_eq_one, one_smul]
    calc ∑ R, w R * m.game.worth (R ∩ S)
        = ∑ R, ∑ i ∈ R ∩ S, w R * m.production i (y R i) := by
          refine Finset.sum_congr rfl fun R _ => ?_
          rw [← hyw R, Finset.mul_sum]
      _ = ∑ i ∈ S, ∑ R with i ∈ R, w R * m.production i (y R i) := by
          simp only [Finset.sum_filter]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun R _ => ?_
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_comm]
      _ ≤ ∑ i ∈ S, m.production i (z i) := Finset.sum_le_sum fun i _ =>
          (m.concaveOn_production i).le_map_sum (fun R _ => hw.nonneg R) (hw.sum_eq_one i)
            fun R _ => (hy R).1 i
      _ ≤ m.game.worth S := (m.isGreatest_worth_game S).2 ⟨z, hz, rfl⟩
      _ = G.worth Finset.univ := by simp [G]
  have hpos : ∀ i ∉ S, 0 ≤ x i := fun i hi => by
    have h := hxR {i}
    simpa [G, Finset.singleton_inter_of_notMem hi] using h
  have hsum : ∑ i ∈ S, x i + ∑ i ∈ Sᶜ, x i = m.game.worth S := by
    rw [Finset.sum_add_sum_compl, hx]
    simp [G]
  have hS := hxR S
  have hSc := Finset.sum_nonneg fun i hi => hpos i (Finset.mem_compl.1 hi)
  simp only [G, Finset.inter_self] at hS
  refine ⟨x, by linarith, fun R hR => ?_⟩
  have h := hxR R
  simpa only [G, Finset.inter_eq_left.2 hR] using h

/-- Suppose that all players have the same production function, and that it never pays to divide a
bundle. Then a coalition is worth the money that one player makes from all its goods. -/
theorem worth_game_of_superadditive {u : (L → ℝ) → ℝ} (hu : ∀ i, m.production i = u)
    (hu₀ : u 0 = 0) (hadd : ∀ x y, 0 ≤ x → 0 ≤ y → u x + u y ≤ u (x + y)) (S : Finset N) :
    m.game.worth S = u (∑ i ∈ S, m.endowment i) := by
  classical
  have hsum (x : N → L → ℝ) (hx : ∀ i, 0 ≤ x i) (T : Finset N) :
      ∑ i ∈ T, u (x i) ≤ u (∑ i ∈ T, x i) := by
    induction T using Finset.induction_on with
    | empty => simp [hu₀]
    | insert i T hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      exact (add_le_add_right ih _).trans
        (hadd _ _ (hx i) (Finset.sum_nonneg fun j _ => hx j))
  refine (m.isGreatest_worth_game S).unique ⟨?_, ?_⟩
  · rcases S.eq_empty_or_nonempty with rfl | ⟨j, hj⟩
    · exact ⟨_, endowment_mem_allocations, by simp [hu₀]⟩
    · refine ⟨Pi.single j (∑ i ∈ S, m.endowment i), ⟨fun i => ?_, fun i hi => ?_, ?_⟩, ?_⟩
      · exact (Pi.single_nonneg.2 (Finset.sum_nonneg fun i _ => m.endowment_nonneg i) :
          0 ≤ (Pi.single j (∑ i ∈ S, m.endowment i) : N → L → ℝ)) i
      · exact Pi.single_eq_of_ne (ne_of_mem_of_not_mem hj hi).symm _
      · rw [Finset.sum_pi_single', ite_eq_left hj]
      · change ∑ i ∈ S, _ = _
        rw [Finset.sum_eq_single_of_mem j hj fun i _ hij => by
          rw [Pi.single_eq_of_ne hij, hu, hu₀], Pi.single_eq_same, hu]
  · rintro _ ⟨x, hx, rfl⟩
    simp only [hu]
    exact (hsum x hx.1 S).trans_eq (by rw [hx.2.2])

end Market

namespace CoalitionalGame

variable {N : Type*} {G : CoalitionalGame N ℝ}

/-- **Theorem of Shapley and Shubik.** A game is totally balanced if and only if it is the game of a
market. One can take the players themselves as the goods.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Theorem 18.40. -/
theorem isTotallyBalanced_iff_exists_market [Finite N] :
    G.IsTotallyBalanced ↔ ∃ m : Market N N, m.game = G := by
  classical
  refine ⟨fun h => ?_, fun ⟨m, hm⟩ => hm ▸ m.isTotallyBalanced_game⟩
  let := Fintype.ofFinite N
  obtain ⟨A, hA⟩ := isTotallyBalanced_iff_exists_isLeast.1 h
  have hne : A.Nonempty := let ⟨⟨a, ha, _⟩, _⟩ := hA ∅; ⟨a, ha⟩
  -- Everybody has the minimum of the linear functions as the production function.
  let u (x : N → ℝ) : ℝ := A.inf' hne fun a => ∑ i, a i * x i
  have hadd (x y : N → ℝ) : u x + u y ≤ u (x + y) := Finset.le_inf' _ _ fun a ha => by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
    exact add_le_add (Finset.inf'_le _ ha) (Finset.inf'_le _ ha)
  have hsmul {c : ℝ} (hc : 0 ≤ c) (x : N → ℝ) : c * u x ≤ u (c • x) :=
    Finset.le_inf' _ _ fun a ha => by
      simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (Finset.inf'_le _ ha) hc
  let m : Market N N :=
    { endowment := fun i => Pi.single i 1
      endowment_nonneg := fun i => Pi.single_nonneg.2 zero_le_one
      production := fun _ => u
      continuousOn_production := fun _ => Continuous.continuousOn <|
        Continuous.finset_inf'_apply hne fun a _ => by fun_prop
      concaveOn_production := fun _ => ⟨convex_Ici 0, fun x _ y _ a b ha hb _ =>
        (add_le_add (hsmul ha x) (hsmul hb y)).trans (hadd _ _)⟩ }
  refine ⟨m, ext fun S => ?_⟩
  rw [Market.worth_game_of_superadditive (u := u) (fun _ => rfl) (by simp [u])
    fun x y _ _ => hadd x y]
  have hS (a : N → ℝ) : ∑ i, a i * (∑ j ∈ S, m.endowment j) i = ∑ i ∈ S, a i := by
    simp [m, Finset.sum_apply, Pi.single_apply]
  simp only [u, hS]
  obtain ⟨⟨a, ha, haS⟩, hle⟩ := hA S
  exact le_antisymm ((Finset.inf'_le _ ha).trans_eq haS)
    (Finset.le_inf' _ _ fun b hb => hle ⟨b, hb, rfl⟩)

end CoalitionalGame

end

end GameTheoryLib
