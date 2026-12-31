module

public import GameTheoryLib.MathlibExtras.RelativeEntropy
public import GameTheoryLib.NormalForm.Replicator
public import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex

import GameTheoryLib.MathlibExtras.GrowthRate
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Paths of the replicator dynamics of a game with several players

Take a finite game and a path of its replicator dynamics.

* A profile is a rest point if and only if each player gets the same payoff from all actions in use
  (`replicator_eq_zero_iff`). So each equilibrium is a rest point, but not the other way around.
* If all actions are in use and the path converges, then the limit is an equilibrium
  (`IsReplicatorPath.isNashEquilibrium_of_tendsto`).
* An action that is always worse than another one disappears
  (`IsReplicatorPath.tendsto_weights_zero`).

Now let there be two players, and let the sum of the payoffs be constant. For an equilibrium, add
the relative entropies of the strategies of both players. This number never grows along a path
(`IsReplicatorPath.antitoneOn_relEntropy`), and it is constant if the equilibrium uses all actions
(`IsReplicatorPath.relEntropy_eq`). So a path that uses all actions does not converge, unless it
starts at an equilibrium (`IsReplicatorPath.eq_of_tendsto`).

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), §6.4.3. The
text says that the dynamics may not lead to equilibria. The proofs follow the case of one population
in Sandholm, *Population Games and Deterministic Evolutionary Dynamics* (2015), Sections 13.5.1.3,
13.7.5.1 and 13.8.1.
-/

namespace GameTheoryLib.StrategicGame

public section

open Convexity Filter MathlibExtras Set
open scoped Topology

variable {N : Type*} [Fintype N] [DecidableEq N] {G : StrategicGame N ℝ}
  {x y : G.mixedExtension.Profile} {i : N}

/-- The payoff of a mixed strategy is the average of the payoffs of its actions. -/
private theorem iConvexComb_deviate (x : G.mixedExtension.Profile) (i : N)
    (p : MixedStrategy (G.strategy i)) :
    (p.iConvexComb fun c =>
      G.expectedPayoff (deviate (G := G.mixedExtension) x i (StdSimplex.single c)) i) =
      G.expectedPayoff (deviate (G := G.mixedExtension) x i p) i :=
  (G.expectedPayoff_update x i p).symm

/-- **Rest points.** The replicator dynamics do not change a profile if and only if for each player,
all actions in use give the average payoff. -/
theorem replicator_eq_zero_iff : (∀ i c, replicator G x i c = 0) ↔
    ∀ i c, 0 < (x i).weights c →
      G.expectedPayoff (deviate (G := G.mixedExtension) x i (StdSimplex.single c)) i =
        G.expectedPayoff x i := by
  refine forall₂_congr fun i c => ?_
  rw [replicator, mul_eq_zero, sub_eq_zero]
  constructor
  · exact fun h hc => h.resolve_left hc.ne'
  · exact fun h => ((x i).weights_nonneg c).eq_or_lt.imp Eq.symm h

/-- Each equilibrium is a rest point of the replicator dynamics. -/
theorem replicator_eq_zero_of_isNashEquilibrium (h : G.mixedExtension.IsNashEquilibrium x) (i : N)
    (c : G.strategy i) : replicator G x i c = 0 :=
  replicator_eq_zero_iff.2 (fun _ _ hc => (h.expectedPayoff_eq_of_pos hc).symm) i c

/-- The growth rate of an action is continuous in the profile. -/
theorem continuous_rate [∀ i, Finite (G.strategy i)] (i : N) (c : G.strategy i) :
    Continuous fun x : G.mixedExtension.Profile =>
      G.expectedPayoff (deviate (G := G.mixedExtension) x i (StdSimplex.single c)) i -
        G.expectedPayoff x i := by
  classical
  have := fun i => Fintype.ofFinite (G.strategy i)
  have hw (j : N) (b : G.strategy j) :
      Continuous fun x : G.mixedExtension.Profile => (x j).weights b :=
    (StdSimplex.continuous_weights_apply ℝ b).comp (continuous_apply j)
  have h : Continuous fun x : G.mixedExtension.Profile => G.expectedPayoff x i := by
    simp only [expectedPayoff_eq_sum]
    exact continuous_finsetSum _ fun a _ =>
      (continuous_finsetProd _ fun j _ => hw j (a j)).mul continuous_const
  exact (h.comp (continuous_id.update i continuous_const)).sub h

namespace IsReplicatorPath

variable {y : ℝ → G.mixedExtension.Profile} {t : ℝ} {z : G.mixedExtension.Profile}

/-- A later part of a path is a path. -/
theorem shift (h : IsReplicatorPath G y) {T : ℝ} (hT : 0 ≤ T) :
    IsReplicatorPath G fun t => y (t + T) := by
  intro t ht i c
  have h₁ := h (t + T) (add_nonneg ht hT) i c
  have h₂ := h₁.scomp t (((hasDerivAt_id t).add_const T).hasDerivWithinAt (s := Ici 0))
    fun s (hs : 0 ≤ s) => add_nonneg hs hT
  exact h₂.congr_deriv (one_smul ℝ _)

section Finite

variable [∀ i, Finite (G.strategy i)]

/-- An action that is in use at time `0` never disappears in finite time. -/
theorem weights_pos (h : IsReplicatorPath G y) {c : G.strategy i} (hc : 0 < (y 0 i).weights c)
    (ht : 0 ≤ t) : 0 < (y t i).weights c := by
  obtain ⟨C, hC⟩ := (isCompact_range (continuous_rate i c).abs).bddAbove
  exact (mul_pos hc (Real.exp_pos _)).trans_le (mul_exp_le (c := -C) (fun s hs => h s hs i c)
    (fun s _ => (y s i).weights_nonneg c)
    (fun s _ => (abs_le.1 (hC ⟨y s, rfl⟩)).1) ht)

/-- An action that is not in use at time `0` never appears. -/
theorem weights_eq_zero (h : IsReplicatorPath G y) {c : G.strategy i}
    (hc : (y 0 i).weights c = 0) (ht : 0 ≤ t) : (y t i).weights c = 0 := by
  obtain ⟨C, hC⟩ := (isCompact_range (continuous_rate i c).abs).bddAbove
  have h₁ := le_mul_exp (fun s hs => h s hs i c) (fun s _ => (y s i).weights_nonneg c)
    (fun s _ => (abs_le.1 (hC ⟨y s, rfl⟩)).2) ht
  rw [hc, zero_mul] at h₁
  exact le_antisymm h₁ ((y t i).weights_nonneg c)

/-- **Limits are equilibria.** If all actions are in use at time `0` and the path converges, then
the limit is an equilibrium. -/
theorem isNashEquilibrium_of_tendsto (h : IsReplicatorPath G y)
    (h₀ : ∀ i c, 0 < (y 0 i).weights c) (hz : Tendsto y atTop (𝓝 z)) :
    G.mixedExtension.IsNashEquilibrium z := by
  have key (i : N) (c : G.strategy i) :
      G.expectedPayoff (deviate (G := G.mixedExtension) z i (StdSimplex.single c)) i ≤
        G.expectedPayoff z i := by
    by_contra! hlt
    obtain ⟨e, he₀, he⟩ := exists_between (sub_pos.2 hlt)
    have hlim := ((continuous_rate i c).tendsto z).comp hz
    obtain ⟨T, hT⟩ := eventually_atTop.1
      ((hlim.eventually_const_lt he).and (eventually_ge_atTop (0 : ℝ)))
    have hT₀ : 0 ≤ T := (hT T le_rfl).2
    obtain ⟨t, ht, hlt'⟩ := exists_rate_lt (fun t ht => h.shift hT₀ t ht i c)
      (fun t _ => (y (t + T) i).weights_nonneg c) (fun t _ => (y (t + T) i).weights_apply_le_one c)
      (h.weights_pos (h₀ i c) (add_nonneg le_rfl hT₀)) he₀
    exact absurd (hT (t + T) (le_add_of_nonneg_left ht)).1 (not_lt.2 hlt'.le)
  intro i p
  change G.expectedPayoff (deviate (G := G.mixedExtension) z i p) i ≤ G.expectedPayoff z i
  rw [← iConvexComb_deviate, ← iConvexComb_const p (G.expectedPayoff z i)]
  exact iConvexComb_mono fun c _ => key i c

/-- **Worse actions disappear.** If the action `b` is always worse than the action `c`, and `c` is
in use at time `0`, then the probability of `b` goes to zero. -/
theorem tendsto_weights_zero (h : IsReplicatorPath G y) {b c : G.strategy i}
    (hc : 0 < (y 0 i).weights c)
    (hbc : ∀ a, G.payoff (deviate a i b) i < G.payoff (deviate a i c) i) :
    Tendsto (fun t => (y t i).weights b) atTop (𝓝 0) := by
  classical
  -- The difference of the payoffs is at least some `g > 0`.
  obtain ⟨g, hg, hgap⟩ : ∃ g > 0, ∀ a, G.payoff (deviate a i b) i + g ≤
      G.payoff (deviate a i c) i := by
    rcases isEmpty_or_nonempty G.Profile with _ | _
    · exact ⟨1, one_pos, fun a => isEmptyElim a⟩
    · obtain ⟨a₀, ha₀⟩ := Finite.exists_min fun a : G.Profile =>
        G.payoff (deviate a i c) i - G.payoff (deviate a i b) i
      exact ⟨_, sub_pos.2 (hbc a₀), fun a => by linarith [ha₀ a]⟩
  have hmix (x : G.mixedExtension.Profile) :
      G.expectedPayoff (deviate (G := G.mixedExtension) x i (StdSimplex.single b)) i + g ≤
        G.expectedPayoff (deviate (G := G.mixedExtension) x i (StdSimplex.single c)) i := by
    rw [← iConvexComb_independentProduct_deviate, ← iConvexComb_independentProduct_deviate,
      ← iConvexComb_add_const]
    exact iConvexComb_mono fun a _ => hgap a
  have hpos {t : ℝ} (ht : 0 ≤ t) := h.weights_pos hc ht
  -- The ratio of the two probabilities shrinks exponentially.
  have hd (t : ℝ) (ht : 0 ≤ t) : HasDerivWithinAt
      (fun t => (y t i).weights b / (y t i).weights c)
      ((y t i).weights b / (y t i).weights c *
        (G.expectedPayoff (deviate (G := G.mixedExtension) (y t) i (StdSimplex.single b)) i -
          G.expectedPayoff (deviate (G := G.mixedExtension) (y t) i (StdSimplex.single c)) i))
      (Ici 0) t := by
    refine ((h t ht i b).fun_div (h t ht i c) (hpos ht).ne').congr_deriv ?_
    have := (hpos ht).ne'
    rw [replicator, replicator]
    field_simp
    ring
  have hle {t : ℝ} (ht : 0 ≤ t) : (y t i).weights b ≤
      (y 0 i).weights b / (y 0 i).weights c * Real.exp (-g * t) := by
    refine le_trans ?_ (le_mul_exp hd
      (fun s hs => div_nonneg ((y s i).weights_nonneg b) (hpos hs).le)
      (fun s _ => by linarith [hmix (y s)]) ht)
    exact le_div_self ((y t i).weights_nonneg b) (hpos ht) ((y t i).weights_apply_le_one c)
  have hlim : Tendsto (fun t => (y 0 i).weights b / (y 0 i).weights c * Real.exp (-g * t)) atTop
      (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hg))).const_mul
        ((y 0 i).weights b / (y 0 i).weights c)
  exact squeeze_zero' (Eventually.of_forall fun t => (y t i).weights_nonneg b)
    ((eventually_ge_atTop 0).mono fun t ht => hle ht) hlim

end Finite

end IsReplicatorPath

/-! ### Two players with opposite interests -/

/-- The total payoff stays constant if the players mix. -/
theorem sum_expectedPayoff {k : ℝ} (hk : ∀ a, ∑ i, G.payoff a i = k)
    (x : G.mixedExtension.Profile) : ∑ i, G.expectedPayoff x i = k := by
  have h (i : N) : G.expectedPayoff x i =
      (independentProduct x).iConvexComb fun a => G.payoff a i := by
    rw [iConvexComb_independentProduct, expectedPayoff]
  simp only [h]
  rw [← iConvexComb_finsetSum, ← iConvexComb_const (independentProduct x) k]
  exact iConvexComb_congr fun a _ => hk a

/-- With two players, the payoff of an action is an average over the actions of the other player. -/
theorem exists_payoff_eq_iConvexComb (hN : Fintype.card N = 2)
    (x₀ : G.mixedExtension.Profile) (i : N)
    (c : G.strategy i) : ∃ j, i ≠ j ∧ ∃ v : G.strategy j → ℝ, ∀ x : G.mixedExtension.Profile,
      G.expectedPayoff (deviate (G := G.mixedExtension) x i (StdSimplex.single c)) i =
        (x j).iConvexComb v := by
  obtain ⟨j, hij, huniv⟩ : ∃ j, i ≠ j ∧ (Finset.univ : Finset N) = {i, j} := by
    obtain ⟨a, b, hab, h⟩ := Finset.card_eq_two.1 (Finset.card_univ.trans hN)
    have hi : i ∈ ({a, b} : Finset N) := h ▸ Finset.mem_univ i
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact ⟨b, hab, h⟩
    · obtain rfl := Finset.mem_singleton.1 hi
      exact ⟨a, hab.symm, h.trans (Finset.pair_comm _ _)⟩
  -- In the game `G'`, all players get the payoff of the player `i`.
  let G' : StrategicGame N ℝ := ⟨G.strategy, fun a _ => G.payoff a i⟩
  let x₁ : G'.mixedExtension.Profile :=
    deviate (G := G.mixedExtension) x₀ i (StdSimplex.single c)
  refine ⟨j, hij, fun b => G'.expectedPayoff (deviate (G := G'.mixedExtension) x₁ j (.single b)) j,
    fun x => ?_⟩
  refine Eq.trans ?_ (G'.expectedPayoff_update x₁ j (x j))
  change G'.expectedPayoff (deviate (G := G.mixedExtension) x i (StdSimplex.single c)) j = _
  congr 1
  funext l
  have hl : l ∈ ({i, j} : Finset N) := huniv ▸ Finset.mem_univ l
  rcases Finset.mem_insert.1 hl with rfl | hl
  · simp only [deviate, x₁, Function.update_self, Function.update_of_ne hij]
  · obtain rfl := Finset.mem_singleton.1 hl
    simp only [deviate, Function.update_self, Function.update_of_ne hij.symm]

/-- With two players, the payoff of `p i` against `x` depends on the payoff of the other player who
uses the strategy from `x` against `p`. -/
theorem exists_opponent (hN : Fintype.card N = 2) {k : ℝ}
    (hk : ∀ a, ∑ i, G.payoff a i = k) (i : N) :
    ∃ j, (∀ f : N → ℝ, ∑ l, f l = f i + f j) ∧ ∀ p x : G.mixedExtension.Profile,
      G.expectedPayoff p i + G.expectedPayoff p j = k ∧
      G.expectedPayoff (deviate (G := G.mixedExtension) x i (p i)) i =
        k - G.expectedPayoff (deviate (G := G.mixedExtension) p j (x j)) j := by
  obtain ⟨j, hij, huniv⟩ : ∃ j, i ≠ j ∧ (Finset.univ : Finset N) = {i, j} := by
    obtain ⟨a, b, hab, h⟩ := Finset.card_eq_two.1 (Finset.card_univ.trans hN)
    have hi : i ∈ ({a, b} : Finset N) := h ▸ Finset.mem_univ i
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact ⟨b, hab, h⟩
    · obtain rfl := Finset.mem_singleton.1 hi
      exact ⟨a, hab.symm, h.trans (Finset.pair_comm _ _)⟩
  have hsum (p : G.mixedExtension.Profile) : G.expectedPayoff p i + G.expectedPayoff p j = k := by
    rw [← sum_expectedPayoff hk p, huniv, Finset.sum_pair hij]
  refine ⟨j, fun f => by rw [huniv, Finset.sum_pair hij], fun p x => ⟨hsum p, ?_⟩⟩
  have h : deviate (G := G.mixedExtension) x i (p i) =
      deviate (G := G.mixedExtension) p j (x j) := by
    funext l
    have hl : l ∈ ({i, j} : Finset N) := huniv ▸ Finset.mem_univ l
    rcases Finset.mem_insert.1 hl with rfl | hl
    · rw [deviate, deviate, Function.update_self, Function.update_of_ne hij]
    · obtain rfl := Finset.mem_singleton.1 hl
      rw [deviate, deviate, Function.update_self, Function.update_of_ne hij.symm]
  rw [h]
  linarith [hsum (deviate (G := G.mixedExtension) p j (x j))]

/-- Suppose that each player `i` gets the same payoff from all actions against `p`. Then the
strategies of `p` give the same payoffs against all strategies. -/
private theorem expectedPayoff_deviate_eq (hN : Fintype.card N = 2) {k : ℝ}
    (hk : ∀ a, ∑ i, G.payoff a i = k) {p : G.mixedExtension.Profile}
    (hp : ∀ i c, G.expectedPayoff (deviate (G := G.mixedExtension) p i (StdSimplex.single c)) i =
      G.expectedPayoff p i) (x : G.mixedExtension.Profile) (i : N) :
    G.expectedPayoff (deviate (G := G.mixedExtension) x i (p i)) i = G.expectedPayoff p i := by
  obtain ⟨j, -, h⟩ := exists_opponent hN hk i
  have h₁ : G.expectedPayoff (deviate (G := G.mixedExtension) p j (x j)) j =
      G.expectedPayoff p j := by
    rw [← iConvexComb_deviate, iConvexComb_congr fun c _ => hp j c, iConvexComb_const]
  rw [(h p x).2, h₁]
  linarith [(h p x).1]

/-- If some equilibrium uses all actions, then against each equilibrium, all actions of a player
give the same payoff. -/
theorem expectedPayoff_single_eq [∀ i, Finite (G.strategy i)] (hN : Fintype.card N = 2)
    {k : ℝ} (hk : ∀ a, ∑ i, G.payoff a i = k) {p z : G.mixedExtension.Profile}
    (hp : G.mixedExtension.IsNashEquilibrium p) (hp₀ : ∀ i c, 0 < (p i).weights c)
    (hz : G.mixedExtension.IsNashEquilibrium z) (i : N) (c : G.strategy i) :
    G.expectedPayoff (deviate (G := G.mixedExtension) z i (StdSimplex.single c)) i =
      G.expectedPayoff z i := by
  have := Fintype.ofFinite (G.strategy i)
  have h₁ (i : N) : G.expectedPayoff (deviate (G := G.mixedExtension) z i (p i)) i =
      G.expectedPayoff p i :=
    expectedPayoff_deviate_eq hN hk (fun i c => (hp.expectedPayoff_eq_of_pos (hp₀ i c)).symm) z i
  have h₂ (i : N) : G.expectedPayoff p i ≤ G.expectedPayoff z i := (h₁ i).symm.trans_le (hz i (p i))
  have h₃ : G.expectedPayoff p i = G.expectedPayoff z i :=
    (Finset.sum_eq_sum_iff_of_le fun i _ => h₂ i).1
      ((sum_expectedPayoff hk p).trans (sum_expectedPayoff hk z).symm) i (Finset.mem_univ i)
  have h₄ := h₁ i
  rw [h₃, ← iConvexComb_deviate, iConvexComb_eq_univ_sum] at h₄
  have h₅ : ∑ c, (p i).weights c * (G.expectedPayoff z i -
      G.expectedPayoff (deviate (G := G.mixedExtension) z i (StdSimplex.single c)) i) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, StdSimplex.total_of_fintype,
      one_mul]
    exact sub_eq_zero.2 h₄.symm
  have h₆ := (Finset.sum_eq_zero_iff_of_nonneg fun c _ => mul_nonneg (hp₀ i c).le
    (sub_nonneg.2 (hz i (StdSimplex.single c)))).1 h₅ c (Finset.mem_univ c)
  exact (sub_eq_zero.1 ((mul_eq_zero.1 h₆).resolve_left (hp₀ i c).ne')).symm

namespace IsReplicatorPath

variable [∀ i, Fintype (G.strategy i)] {y : ℝ → G.mixedExtension.Profile} {t k : ℝ}
  {p z : G.mixedExtension.Profile}

/-- The relative entropy of `p` changes with the average payoffs minus the payoffs of `p`. This
holds for any finite number of players. -/
theorem hasDerivWithinAt_relEntropy (h : IsReplicatorPath G y) (ht : 0 ≤ t)
    (hp : ∀ i c, 0 < (p i).weights c → 0 < (y t i).weights c) :
    HasDerivWithinAt (fun t => ∑ i, relEntropy (p i) (y t i))
      (∑ i, (G.expectedPayoff (y t) i -
        G.expectedPayoff (deviate (G := G.mixedExtension) (y t) i (p i)) i)) (Ici 0) t :=
  HasDerivWithinAt.fun_sum fun i _ => by
    rw [← iConvexComb_deviate]
    exact hasDerivWithinAt_relEntropy_of_rate (h t ht i) (hp i)

/-- **The distance to an equilibrium never grows.** Let there be two players, and let the sum of the
payoffs be constant. Then along each path, the total relative entropy of an equilibrium does not
grow. At the start, the path has to use the actions of the equilibrium. -/
theorem antitoneOn_relEntropy (hN : Fintype.card N = 2) (hk : ∀ a, ∑ i, G.payoff a i = k)
    (h : IsReplicatorPath G y) (hp : G.mixedExtension.IsNashEquilibrium p)
    (h₀ : ∀ i c, 0 < (p i).weights c → 0 < (y 0 i).weights c) :
    AntitoneOn (fun t => ∑ i, relEntropy (p i) (y t i)) (Ici 0) := by
  have hd (t : ℝ) (ht : 0 ≤ t) := h.hasDerivWithinAt_relEntropy (p := p) ht
    fun i c hc => h.weights_pos (h₀ i c hc) ht
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) (f' := fun t => ∑ i,
    (G.expectedPayoff (y t) i -
      G.expectedPayoff (deviate (G := G.mixedExtension) (y t) i (p i)) i))
    (fun t ht => (hd t ht).continuousWithinAt) (fun t ht => ?_) fun t ht => ?_
  · rw [interior_Ici] at ht ⊢
    exact (hd t (le_of_lt ht)).mono Ioi_subset_Ici_self
  · rw [Finset.sum_sub_distrib, sum_expectedPayoff hk, ← sum_expectedPayoff hk p,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_nonpos fun i _ => ?_
    obtain ⟨j, -, hj⟩ := exists_opponent hN hk i
    have h₁ : G.expectedPayoff (deviate (G := G.mixedExtension) p j (y t j)) j ≤
        G.expectedPayoff p j := hp j (y t j)
    rw [(hj p (y t)).2]
    linarith [(hj p (y t)).1]

private theorem relEntropy_eq' (hN : Fintype.card N = 2) (hk : ∀ a, ∑ i, G.payoff a i = k)
    (h : IsReplicatorPath G y)
    (hp : ∀ i c, G.expectedPayoff (deviate (G := G.mixedExtension) p i (StdSimplex.single c)) i =
      G.expectedPayoff p i)
    (h₀ : ∀ i c, 0 < (p i).weights c → 0 < (y 0 i).weights c) (ht : 0 ≤ t) :
    ∑ i, relEntropy (p i) (y t i) = ∑ i, relEntropy (p i) (y 0 i) := by
  have hd (t : ℝ) (ht : 0 ≤ t) :
      HasDerivWithinAt (fun t => ∑ i, relEntropy (p i) (y t i)) 0 (Ici 0) t := by
    refine (h.hasDerivWithinAt_relEntropy (p := p) ht
      fun i c hc => h.weights_pos (h₀ i c hc) ht).congr_deriv ?_
    simp only [expectedPayoff_deviate_eq hN hk hp]
    rw [Finset.sum_sub_distrib, sum_expectedPayoff hk, sum_expectedPayoff hk, sub_self]
  have hcont : ContinuousOn (fun t => ∑ i, relEntropy (p i) (y t i)) (Ici 0) :=
    fun t ht => (hd t ht).continuousWithinAt
  have hint (t : ℝ) (ht : t ∈ interior (Ici (0 : ℝ))) :
      HasDerivWithinAt (fun t => ∑ i, relEntropy (p i) (y t i)) 0 (interior (Ici 0)) t := by
    rw [interior_Ici] at ht ⊢
    exact (hd t (le_of_lt ht)).mono Ioi_subset_Ici_self
  exact le_antisymm
    (antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) hcont hint (fun _ _ => le_rfl)
      self_mem_Ici ht ht)
    (monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) hcont hint (fun _ _ => le_rfl)
      self_mem_Ici ht ht)

/-- **The distance to an equilibrium that uses all actions is constant**, for two players and a
constant sum of the payoffs. -/
theorem relEntropy_eq (hN : Fintype.card N = 2) (hk : ∀ a, ∑ i, G.payoff a i = k)
    (h : IsReplicatorPath G y) (hp : G.mixedExtension.IsNashEquilibrium p)
    (hp₀ : ∀ i c, 0 < (p i).weights c) (h₀ : ∀ i c, 0 < (y 0 i).weights c) (ht : 0 ≤ t) :
    ∑ i, relEntropy (p i) (y t i) = ∑ i, relEntropy (p i) (y 0 i) :=
  relEntropy_eq' hN hk h (fun i c => (hp.expectedPayoff_eq_of_pos (hp₀ i c)).symm)
    (fun i c _ => h₀ i c) ht

/-- **The dynamics do not converge.** Let there be two players, let the sum of the payoffs be
constant, and let some equilibrium use all actions. If a path uses all actions and converges, then
it does not move at all. -/
theorem eq_of_tendsto {G : StrategicGame N ℝ} [∀ i, Finite (G.strategy i)]
    {y : ℝ → G.mixedExtension.Profile} {p z : G.mixedExtension.Profile}
    (hN : Fintype.card N = 2) (hk : ∀ a, ∑ i, G.payoff a i = k)
    (h : IsReplicatorPath G y) (hp : G.mixedExtension.IsNashEquilibrium p)
    (hp₀ : ∀ i c, 0 < (p i).weights c) (h₀ : ∀ i c, 0 < (y 0 i).weights c)
    (hz : Tendsto y atTop (𝓝 z)) (ht : 0 ≤ t) : y t = z := by
  have := fun i => Fintype.ofFinite (G.strategy i)
  have hzN := h.isNashEquilibrium_of_tendsto h₀ hz
  have hconst {s : ℝ} (hs : 0 ≤ s) := relEntropy_eq' hN hk h
    (fun i c => expectedPayoff_single_eq hN hk hp hp₀ hzN i c) (fun i c _ => h₀ i c) hs
  have hlim : Tendsto (fun s => ∑ i, relEntropy (z i) (y s i)) atTop (𝓝 0) := by
    have h₁ : Tendsto (fun s => ∑ i, relEntropy (z i) (y s i)) atTop
        (𝓝 (∑ i, relEntropy (z i) (z i))) :=
      tendsto_finsetSum _ fun i _ => ((continuousAt_relEntropy fun _ => id).tendsto).comp
        (((continuous_apply i).tendsto z).comp hz)
    simpa using h₁
  have h₂ : ∑ i, relEntropy (z i) (y 0 i) = 0 :=
    tendsto_nhds_unique (tendsto_const_nhds.congr'
      ((eventually_ge_atTop 0).mono fun s hs => (hconst hs).symm)) hlim
  have h₃ : ∑ i, relEntropy (z i) (y t i) = 0 := (hconst ht).trans h₂
  have hpos (i : N) (c : G.strategy i) (_ : 0 < (z i).weights c) : 0 < (y t i).weights c :=
    h.weights_pos (h₀ i c) ht
  funext i
  have h₄ := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => relEntropy_nonneg (hpos i)).1 h₃ i
    (Finset.mem_univ i)
  refine StdSimplex.weights_inj.1 (Finsupp.ext fun c => ?_)
  have h₅ := sq_weights_sub_le_relEntropy (hpos i) c
  rw [h₄, mul_zero] at h₅
  exact (sub_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm h₅ (sq_nonneg _)))).symm

end IsReplicatorPath

end

end GameTheoryLib.StrategicGame
