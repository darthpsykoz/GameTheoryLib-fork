import GameTheoryLib.NormalForm.Potential.Congestion
import GameTheoryLib.Population
import GameTheoryLib.Repeated.Learning.FictitiousPlay
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Convexity GameTheoryLib GameTheoryLib.PopulationGame Filter
open scoped Topology

variable {A : Type*} {x p : StdSimplex ℝ A}

section Equilibrium

-- If all actions always earn the same, then every state is a Nash equilibrium.
example (c : StdSimplex ℝ A → ℝ) : IsNashEquilibrium ⟨fun x _ => c x⟩ x :=
  isNashEquilibrium_iff_forall_mem_support.mpr fun _ _ _ => le_rfl

-- In random matching, a Nash equilibrium of the population gives one in mixed strategies.
example {u : A → A → ℝ} (h : (matching u).IsNashEquilibrium x) :
    ∃ μ, (TwoPlayerGame.mk u fun a b => u b a).toStrategicGame.mixedExtension.IsNashEquilibrium μ :=
  ⟨_, isNashEquilibrium_matching_iff.mp h⟩

-- Every symmetric game with two players and finitely many actions has a symmetric equilibrium in mixed
-- strategies.
example [Finite A] [Nonempty A] (u : A → A → ℝ) : ∃ x : MixedStrategy A,
    (TwoPlayerGame.mk u fun a b => u b a).toStrategicGame.mixedExtension.IsNashEquilibrium
      (fun | .row => x | .col => x) := by
  obtain ⟨x, hx⟩ := (matching u).exists_isNashEquilibrium (continuous_payoff_matching u)
  exact ⟨x, isNashEquilibrium_matching_iff.mp hx⟩

end Equilibrium

section Logit

-- A game that ignores the state has exactly one logit equilibrium, also if all actions are tied.
example [Finite A] [Nonempty A] (c : A → ℝ) :
    ∃! x, IsLogitEquilibrium ⟨fun _ => c⟩ 1 x :=
  IsContractive.existsUnique_isLogitEquilibrium (fun _ _ => le_rfl) one_pos fun _ =>
    continuous_const

-- Random matching always has a logit equilibrium, and it uses all actions.
example [Finite A] [Nonempty A] (u : A → A → ℝ) :
    ∃ x, (matching u).IsLogitEquilibrium 2 x ∧ ∀ a, 0 < x.weights a :=
  (exists_isLogitEquilibrium two_pos (continuous_payoff_matching u)).imp fun _ h =>
    ⟨h, h.weights_pos two_pos⟩

-- Two actions with the same payoff are used equally often.
example [Fintype A] [Nonempty A] {G : PopulationGame A} (h : G.IsLogitEquilibrium 1 x) {a b : A}
    (hab : G.payoff x a = G.payoff x b) : x.weights a = x.weights b := by
  rw [(isLogitEquilibrium_iff one_pos).mp h]
  simp [hab]

-- With two actions and a small weight of the entropy, a change gains little.
example {G : PopulationGame Bool} {x : StdSimplex ℝ Bool} (h : G.IsLogitEquilibrium (1 / 10) x)
    (a : Bool) : G.groupPayoff (.single a) x ≤ G.groupPayoff x x + 1 / 10 * Real.log 2 := by
  simpa using h.groupPayoff_le (by norm_num) (.single a)

-- A state that is a logit equilibrium for the weights `1 / (n + 1)` is a Nash equilibrium.
example [Finite A] {G : PopulationGame A} (hG : ∀ a, Continuous fun x => G.payoff x a)
    (h : ∀ n : ℕ, G.IsLogitEquilibrium (1 / (n + 1)) x) : G.IsNashEquilibrium x :=
  isNashEquilibrium_of_tendsto_isLogitEquilibrium hG (fun _ => by positivity) h
    tendsto_one_div_add_atTop_nhds_zero_nat tendsto_const_nhds

-- The case without an entropy reward needs no finiteness.
example {A : Type*} {G : PopulationGame A} {x : StdSimplex ℝ A} (h : G.IsNashEquilibrium x) :
    G.IsLogitEquilibrium 0 x :=
  isLogitEquilibrium_zero.mpr h

end Logit

section Stability

variable {u : A → A → ℝ}

-- A state that is the only best reply to itself is evolutionarily stable in random matching.
example [Finite A]
    (h : ∀ y, y ≠ x → (matching u).groupPayoff y x < (matching u).groupPayoff x x) :
    (matching u).IsEvolutionarilyStable x := by
  refine isEvolutionarilyStable_matching_iff.mpr (resistsMutants_matching_iff.mpr
    ⟨fun y => ?_, fun y hy heq => absurd heq (h y hy).ne⟩)
  by_cases hy : y = x
  · rw [hy]
  · exact (h y hy).le

-- A strictly contractive game has at most one Nash equilibrium.
example {G : PopulationGame A} (h : G.IsStrictlyContractive) (hx : G.IsNashEquilibrium x)
    (hp : G.IsNashEquilibrium p) : p = x :=
  (h.isGloballyEvolutionarilyStable hx).eq_of_isNashEquilibrium hp

-- A symmetric zero-sum game has a symmetric equilibrium in mixed strategies.
example [Fintype A] [Nonempty A] (hu : ∀ a b, u a b = -u b a) :
    ∃ x, (matching u).IsNashEquilibrium x := by
  have h (x y : StdSimplex ℝ A) :
      (matching u).groupPayoff x y = -(matching u).groupPayoff y x := by
    simp only [groupPayoff_eq_sum, matching, MathlibExtras.iConvexComb_eq_univ_sum,
      Finset.mul_sum, ← Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [hu b a]
    ring
  refine IsContractive.exists_isNashEquilibrium (fun x y => ?_) (continuous_payoff_matching u)
  linarith [h x x, h y y, h x y]

-- A stable state with all actions in use survives small changes of the payoffs, and it is proper.
example [Finite A] (h : (matching u).ResistsMutants x) (hx : ∀ a, 0 < x.weights a) :
    (∀ᶠ v in 𝓝 u, ∃ y, (matching v).ResistsMutants y) ∧
      (TwoPlayerGame.mk u fun a b => u b a).toStrategicGame.IsProperEquilibrium
        (fun | .row => x | .col => x) := by
  have hreg : IsRegular u x := fun a _ => (hx a).ne'
  exact ⟨(h.eventually_exists_resistsMutants hreg univ_mem).mono fun v ⟨y, _, hy, _⟩ => ⟨y, hy⟩,
    h.isProperEquilibrium hreg⟩

end Stability

section Replicator

variable [Fintype A] {G : PopulationGame A} {K : ℝ}

-- A path that starts at a Nash equilibrium stays there.
example (hK : G.IsLipschitz K) (hp : G.IsNashEquilibrium p) {x : ℝ → StdSimplex ℝ A}
    (hx : G.IsReplicatorSolution x) (h₀ : x 0 = p) {t : ℝ} (ht : 0 ≤ t) : x t = p :=
  hx.eqOn hK hp.isReplicatorSolution h₀ ht

-- In random matching, let a stable state use every action. A path leads there from every state that
-- uses every action.
example {u : A → A → ℝ} (hK : ∀ a b, |u a b| ≤ K) (h : (matching u).ResistsMutants p)
    (hp : ∀ a, 0 < p.weights a) (y : StdSimplex ℝ A) (hy : ∀ a, 0 < y.weights a) :
    ∃ x, (matching u).IsReplicatorSolution x ∧ x 0 = y ∧ Tendsto x atTop (𝓝 p) := by
  obtain ⟨x, hx, rfl⟩ := (isLipschitz_matching hK).exists_isReplicatorSolution y
  exact ⟨x, hx, rfl, (h.isGloballyEvolutionarilyStable hp).tendsto (continuous_payoff_matching u)
    hx fun a _ => hy a⟩

-- If the dynamics are permanent, then an equilibrium that uses all actions is the only one, and it is
-- also the limit of the averages over time.
example [Nonempty A] {u : A → A → ℝ} (h : (matching u).IsPermanent) :
    ∃ p, (matching u).IsNashEquilibrium p ∧ ∀ x, (matching u).IsReplicatorSolution x →
      (∀ a, 0 < (x 0).weights a) → ∀ a,
        Tendsto (fun T => T⁻¹ * ∫ t in 0..T, (x t).weights a) atTop (𝓝 (p.weights a)) := by
  obtain ⟨p, ⟨hp, hp₀⟩, -⟩ := h.existsUnique_isNashEquilibrium
  exact ⟨p, hp, fun x hx h₀ => h.tendsto_timeAverage hp hp₀ hx h₀⟩

-- If a state that uses all actions resists mutants, then the dynamics are permanent.
example {u : A → A → ℝ} (h : (matching u).ResistsMutants p) (hp : ∀ a, 0 < p.weights a) :
    (matching u).IsPermanent := by
  refine isPermanent_of_forall_groupPayoff_lt hp fun z ⟨a, ha⟩ _ =>
    h.isGloballyEvolutionarilyStable hp z ?_
  rintro rfl
  exact (hp a).ne' ha

-- Two paths that start close together are close together at each time.
example (hK : G.IsLipschitz K) : ∃ C, ∀ x y, G.IsReplicatorSolution x → G.IsReplicatorSolution y →
    ∀ a, |(x 1).weights a - (y 1).weights a| ≤
      MathlibExtras.l1Dist (x 0) (y 0) * Real.exp C := by
  obtain ⟨C, hC⟩ := hK.exists_abs_sub_le
  exact ⟨C, fun x y hx hy a => by simpa using hC x y hx hy 1 zero_le_one a⟩

-- A strictly dominated action becomes rare.
example (hG : ∀ a, Continuous fun x => G.payoff x a) {x : ℝ → StdSimplex ℝ A}
    (hx : G.IsReplicatorSolution x) {a b : A} (hab : ∀ y, G.payoff y a < G.payoff y b)
    (hb : 0 < (x 0).weights b) : ∀ᶠ t in atTop, (x t).weights a < 1 / 100 := by
  refine (hx.tendsto_weights_zero (q := .single b) hG (fun c hc => ?_)
    fun y => ?_).eventually_lt_const
    (by norm_num)
  · by_cases hcb : b = c
    · exact hcb ▸ hb
    · simp [hcb] at hc
  · rw [groupPayoff_single]
    exact hab y

-- If `a` is the only best reply to itself, then paths that start close to it converge to it.
example (hK : G.IsLipschitz K) {a : A}
    (h : ∀ b, b ≠ a → G.payoff (.single a) b < G.payoff (.single a) a) :
    ∀ᶠ y in 𝓝 (.single a), ∀ x, G.IsReplicatorSolution x → x 0 = y →
      Tendsto x atTop (𝓝 (.single a)) :=
  (isEvolutionarilyStable_single hK.continuous_payoff h).eventually_tendsto hK.continuous_payoff

-- Let a state be stable. Agents with a mixed strategy `q` meet agents with pure
-- actions. If the mean strategy starts close to the stable state, then it converges to it.
example {u : A → A → ℝ} (h : (matching u).ResistsMutants p) (q : StdSimplex ℝ A) :
    ∀ᶠ m in 𝓝 p, ∀ x, (mixedTypes u fun i : Option A => i.elim q .single).IsReplicatorSolution x →
      (x 0).iConvexComb (fun i : Option A => i.elim q .single) = m →
        ∃ z, z.iConvexComb (fun i : Option A => i.elim q .single) = p ∧ Tendsto x atTop (𝓝 z) :=
  h.eventually_exists_tendsto _

end Replicator

section Revision

-- In a game with common interests, the comparison rule leads to equilibria from each start.
example [Fintype A] {u : A → A → ℝ} {K : ℝ} (hK : ∀ a b, |u a b| ≤ K) (hu : ∀ a b, u a b = u b a)
    (y : StdSimplex ℝ A) : ∃ x, IsRevisionPath ((matching u).comparisonRule 1) x ∧ x 0 = y ∧
      ∀ z, MapClusterPt z atTop x → (matching u).IsNashEquilibrium z := by
  obtain ⟨x, hx, rfl⟩ := (isLipschitz_matching hK).exists_isRevisionPath_comparisonRule le_rfl y
  exact ⟨x, hx, rfl, fun z => hx.isNashEquilibrium_of_commonInterest hu
    (continuous_drift (continuous_comparisonRule (continuous_payoff_matching u) zero_le_one))
    (hasPositiveCorrelation_comparisonRule one_pos) (hasNashStationarity_comparisonRule one_pos)⟩

-- The excess payoff rule finds the equilibrium of a load game.
example [Fintype A] [Nonempty A] {c : A → ℝ → ℝ} (hc : ∀ a, Continuous (c a))
    (hc' : ∀ a, StrictAnti (c a)) : ∃ z, (loadGame c).IsNashEquilibrium z ∧
      ∀ x, IsRevisionPath (loadGame c).excessPayoffRule x → Tendsto x atTop (𝓝 z) := by
  obtain ⟨z, hz, h⟩ := exists_forall_tendsto_loadGame hc hc'
  exact ⟨z, (hz z).2 rfl, h _
    (continuous_drift (continuous_excessPayoffRule (continuous_payoff_loadGame hc)))
    hasPositiveCorrelation_excessPayoffRule hasNashStationarity_excessPayoffRule⟩

-- In a contractive game, the comparison rule leads to equilibria from each start.
example [Fintype A] {u : A → A → ℝ} {K : ℝ} (hK : ∀ a b, |u a b| ≤ K)
    (hu : (matching u).IsContractive) (y : StdSimplex ℝ A) :
    ∃ x, IsRevisionPath ((matching u).comparisonRule 1) x ∧ x 0 = y ∧
      ∃ z, MapClusterPt z atTop x ∧ (matching u).IsNashEquilibrium z := by
  obtain ⟨x, hx, rfl⟩ := (isLipschitz_matching hK).exists_isRevisionPath_comparisonRule le_rfl y
  obtain ⟨z, -, hz⟩ := isCompact_univ.exists_mapClusterPt (f := atTop) (u := x) (by simp)
  exact ⟨x, hx, rfl, z, hz, hu.isNashEquilibrium_of_comparisonRule hx hz⟩

-- With continuous payoffs and little noise, a population of logit users can rest at a state where
-- nobody gains more than `ε`.
example [Fintype A] [Nonempty A] {G : PopulationGame A} (hG : ∀ a, Continuous fun x => G.payoff x a)
    {ε : ℝ} (hε : 0 < ε) : ∃ η > 0, ∃ x, (∀ a, drift (G.logitRule η) x a = 0) ∧
      ∀ y, G.groupPayoff y x ≤ G.groupPayoff x x + ε := by
  have hn : 0 ≤ Real.log (Fintype.card A) := Real.log_natCast_nonneg _
  have hη : 0 < ε / (1 + Real.log (Fintype.card A)) := by positivity
  obtain ⟨x, hx⟩ := exists_logit_eq hG (ε / (1 + Real.log (Fintype.card A)))
  refine ⟨_, hη, x, drift_logitRule_eq_zero_iff.2 hx, fun y => ?_⟩
  refine (groupPayoff_le_of_logit_eq hη hx y).trans (add_le_add_right ?_ _)
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith

-- In a contractive game, two paths of the logit rule come together.
example [Fintype A] [Nonempty A] {u : A → A → ℝ} (h : (matching u).IsContractive)
    {x y : ℝ → StdSimplex ℝ A} (hx : IsRevisionPath ((matching u).logitRule 2) x)
    (hy : IsRevisionPath ((matching u).logitRule 2) y) (a : A) :
    Tendsto (fun t => (x t).weights a - (y t).weights a) atTop (𝓝 0) := by
  obtain ⟨z, -, hz⟩ := h.exists_forall_tendsto_logitRule two_pos
  have hc := (StdSimplex.continuous_weights_apply ℝ a).tendsto z
  simpa using (hc.comp (hz x hx)).sub (hc.comp (hz y hy))

end Revision

section Tolls

-- One of two roads takes much more time, so nobody wants to use it. With tolls, half of the traffic
-- uses it.
example : ∃ β : Bool → ℝ, ∀ x,
    (loadGame (withTolls (fun b s => cond b (-s) (-s - 10)) β)).IsNashEquilibrium x →
      x.weights true = x.weights false := by
  let z : StdSimplex ℝ Bool := ⟨Finsupp.equivFunOnFinite.symm fun _ => 1 / 2, fun s => by simp, by
    rw [Finsupp.sum_fintype _ _ fun _ => rfl]
    simp⟩
  refine ⟨fun b => cond b (-(1 / 2)) (-(1 / 2) - 10), fun x hx => ?_⟩
  have h := (isNashEquilibrium_withTolls_iff (z := z) (k := 0)
    (by rintro (_ | _) s - t - h <;> simp only [Bool.cond_true, Bool.cond_false] <;> linarith)
    (by rintro (_ | _) <;> simp [z])).1 hx
  simp [h, z]

-- If the state changes, then tolls from the difference of the payoffs cannot all be nonnegative.
example [Finite A] {c : A → ℝ → ℝ} (hc : ∀ a, StrictAntiOn (c a) (Set.Icc 0 1)) (h : x ≠ p) :
    ¬∀ a, 0 ≤ c a (p.weights a) - c a (x.weights a) := fun h₀ => by
  obtain ⟨⟨a, ha⟩, -⟩ := exists_toll_neg_and_pos hc h fun _ => rfl
  exact (h₀ a).not_gt ha

-- The users of an action share a value with a group of size `1 / 4` that never moves. At an
-- equilibrium, the users get at least half of the best total.
example [Finite A] {v : A → ℝ} (hv : ∀ a, 0 ≤ v a)
    (hx : (loadGame fun a s => v a / (s + 1 / 4)).IsNashEquilibrium x) :
    (loadGame fun a s => v a / (s + 1 / 4)).welfare p ≤
      2 * (loadGame fun a s => v a / (s + 1 / 4)).welfare x := by
  refine hx.welfare_le_two_mul (fun a s hs t _ h => ?_) (fun a s hs => ?_)
    (fun a s hs t ht h => ?_) p
  · have := hs.1
    exact div_le_div_of_nonneg_left (hv a) (by linarith) (by linarith)
  · have := hs.1
    exact div_nonneg (hv a) (by linarith)
  · have h₁ := hs.1
    have h₂ := ht.1
    simp only [mul_div_assoc']
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith [mul_nonneg (hv a) (sub_nonneg.2 h)]

end Tolls

section CrowdedPlaces

open CrowdedPlaces

-- If exactly the excess leaves each of two places, then half of the excess is gone after one step.
example {M x : Bool → ℝ} (hx : ∀ j, 0 ≤ x j) (hM : ∑ j, x j ≤ ∑ j, M j) :
    excess M (step (fun j y => max 0 (y - M j)) x) ≤ (1 - 1 / 2) * excess M x := by
  have hw : IsCautious M (∑ j, x j) 1 fun j y => max 0 (y - M j) :=
    ⟨fun j y _ h => max_eq_left (sub_nonpos.2 h), fun j y _ _ => by simp,
      fun j y h _ => (max_eq_right (sub_nonneg.2 h)).le⟩
  simpa using excess_step_le hw zero_le_one le_rfl hx rfl hM

end CrowdedPlaces

section Classes

variable {Θ : Type*} [Finite Θ] {w : StdSimplex ℝ Θ}

-- Finitely many classes choose between finitely many roads. The time on a road is its load plus a
-- number for the class and the road. There is an equilibrium, and the loads are always the same.
example [Finite A] [Nonempty A] (e : Θ → A → ℝ) :
    ∃! z : StdSimplex ℝ A, ∃ x : Θ → StdSimplex ℝ A,
      (ClassGame.loadGame w fun θ a s => -s + e θ a).IsNashEquilibrium x ∧ w.iConvexComb x = z := by
  obtain ⟨x, hx⟩ := ClassGame.exists_isNashEquilibrium_loadGame (w := w)
    (c := fun θ a s => -s + e θ a) fun θ a => by fun_prop
  refine ⟨_, ⟨x, hx, rfl⟩, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  exact ClassGame.iConvexComb_eq_of_isNashEquilibrium (d := fun _ s => -s)
    (fun _ _ _ _ _ h => neg_lt_neg h) hy hx

-- Under the replicator dynamics, the loads of the roads converge from each start that uses all roads.
example [Finite A] [Nonempty A] (hw : ∀ θ, 0 < w.weights θ) (e : Θ → A → ℝ) :
    ∃ z : StdSimplex ℝ A, ∀ y, (ClassGame.loadGame w fun θ a s => -s + e θ a).IsReplicatorPath y →
      (∀ θ a, 0 < (y 0 θ).weights a) → Tendsto (fun t => w.iConvexComb (y t)) atTop (𝓝 z) := by
  obtain ⟨x, hx⟩ := ClassGame.exists_isNashEquilibrium_loadGame (w := w)
    (c := fun θ a s => -s + e θ a) fun θ a => by fun_prop
  exact ⟨_, fun y hy h₀ => hy.tendsto_loads (d := fun _ s => -s)
    (fun _ _ _ _ _ h => neg_lt_neg h) (fun _ => continuousOn_neg) hw hx fun θ a _ => h₀ θ a⟩

-- Some classes use the excess payoff rule and the others compare two roads. The population rests
-- exactly at the equilibria, and the loads of the roads converge from each start.
example [Finite A] [Nonempty A] (hw : ∀ θ, 0 < w.weights θ) (e : Θ → A → ℝ) (b : Θ → Bool) :
    let := Fintype.ofFinite A
    let G := ClassGame.loadGame w fun θ (a : A) s => -s + e θ a
    let ρ := ClassGame.perClass
      (fun θ H => if b θ then H.excessPayoffRule else H.comparisonRule 1) G
    (∀ x, (∀ θ a, ClassGame.drift ρ x θ a = 0) ↔ G.IsNashEquilibrium x) ∧
      ∃ z : StdSimplex ℝ A, ∀ y, ClassGame.IsRevisionPath ρ y →
        Tendsto (fun t => w.iConvexComb (y t)) atTop (𝓝 z) := by
  intro _ G ρ
  have hG : ∀ θ a, Continuous fun x => G.payoff x θ a :=
    ClassGame.continuous_payoff_loadGame fun θ a => by fun_prop
  have hρ : G.HasNashStationarity ρ := ClassGame.hasNashStationarity_perClass fun θ H => by
    split_ifs
    · exact hasNashStationarity_excessPayoffRule
    · exact hasNashStationarity_comparisonRule one_pos
  have hρ' : G.HasPositiveCorrelation ρ :=
    ClassGame.hasPositiveCorrelation_perClass fun θ H => by
      split_ifs
      · exact hasPositiveCorrelation_excessPayoffRule
      · exact hasPositiveCorrelation_comparisonRule one_pos
  have hρc (θ : Θ) (a c : A) : Continuous fun x => ρ x θ a c := by
    by_cases h : b θ
    · simpa only [ρ, ClassGame.perClass, h, ite_true] using
        ClassGame.continuous_excessPayoffRule hG θ a c
    · simpa only [ρ, ClassGame.perClass, h, Bool.false_eq_true, ite_false] using
        ClassGame.continuous_comparisonRule hG zero_le_one θ a c
  obtain ⟨x, hx⟩ := ClassGame.exists_isNashEquilibrium hG
  exact ⟨hρ, _, fun y hy => hy.tendsto_loads (d := fun _ s => -s)
    (fun _ _ _ _ _ h => neg_lt_neg h) (fun _ => continuousOn_neg) hw
    (ClassGame.continuous_drift hρc) hρ' hρ hx⟩

-- If delays grow linearly, then with best responses, the possible gain falls at an exponential rate.
example {Θ : Type*} [Fintype Θ] {w : StdSimplex ℝ Θ} [Finite A] (e : Θ → A → ℝ)
    {y : ℝ → Θ → StdSimplex ℝ A}
    (hy : (ClassGame.loadGame w fun θ a s => -1 * s + e θ a).IsBestResponsePath y) :
    (ClassGame.loadGame w fun θ a s => -1 * s + e θ a).gain w.weights (y 5) ≤
      Real.exp (-5) * (ClassGame.loadGame w fun θ a s => -1 * s + e θ a).gain w.weights (y 0) :=
  hy.gain_le_loadGame (r := fun _ => -1) (fun _ => by norm_num) (by norm_num)

-- Drivers who sometimes take a wrong road: the traffic converges from each start.
example [Fintype A] [Nonempty A] (hw : ∀ θ, 0 < w.weights θ) (e : Θ → A → ℝ) :
    ∃ z, ∀ y, (ClassGame.loadGame w fun θ a s => -s + e θ a).IsLogitPath (fun _ => 1 / 10) y →
      Tendsto y atTop (𝓝 z) := by
  obtain ⟨z, -, hz⟩ := ClassGame.exists_forall_tendsto_logit_loadGame (e := e)
    (d := fun _ s => -s) hw (η := fun _ => 1 / 10) (fun _ => by norm_num)
    (fun _ _ _ _ _ h => neg_le_neg h) fun _ => continuousOn_neg
  exact ⟨z, hz⟩

-- Along the best response dynamics, the loads of the roads converge from each start.
example [Finite A] (hw : ∀ θ, 0 < w.weights θ) (e : Θ → A → ℝ) (x : Θ → StdSimplex ℝ A) :
    ∃ z : StdSimplex ℝ A, ∃ y, (ClassGame.loadGame w fun θ a s => -s + e θ a).IsBestResponsePath y ∧
      y 0 = x ∧ Tendsto (fun t => w.iConvexComb (y t)) atTop (𝓝 z) := by
  obtain ⟨y, hy, hy₀⟩ := ClassGame.exists_isBestResponsePath_loadGame (w := w)
    (c := fun θ a s => -s + e θ a) (K := 1) (fun θ a s _ t _ => by
      rw [add_sub_add_right_eq_sub, neg_sub_neg, abs_sub_comm, one_mul]) x
  have : Nonempty A := by
    obtain ⟨a, -⟩ := (w.iConvexComb x).support_weights_nonempty
    exact ⟨a⟩
  obtain ⟨p, hp⟩ := ClassGame.exists_isNashEquilibrium_loadGame (w := w)
    (c := fun θ a s => -s + e θ a) fun θ a => by fun_prop
  exact ⟨_, y, hy, hy₀, hy.tendsto_loads (d := fun _ s => -s)
    (fun _ _ _ _ _ h => neg_lt_neg h) (fun _ => continuousOn_neg) hw hp⟩

end Classes

section Players

/-- Two players want to choose the same side. -/
private def sameSide : StrategicGame (Fin 2) ℝ where
  strategy _ := Bool
  payoff a _ := if a 0 = a 1 then 1 else 0

private instance (i : Fin 2) : Finite (sameSide.strategy i) := inferInstanceAs (Finite Bool)

private theorem isStrict_sameSide (b : Bool) :
    sameSide.IsStrictNashEquilibrium fun _ => b := by
  intro i (c : Bool) (hc : c ≠ b)
  fin_cases i
  · change (if c = b then (1 : ℝ) else 0) < if b = b then 1 else 0
    simp [hc]
  · change (if b = c then (1 : ℝ) else 0) < if b = b then 1 else 0
    simp [hc.symm]

-- Both sides attract the paths that start close to them.
example (b : Bool) :
    ∀ᶠ x in 𝓝 (fun _ => .single b : ∀ i, StdSimplex ℝ (sameSide.strategy i)),
      ∀ y, sameSide.IsReplicatorPath y → y 0 = x → Tendsto y atTop (𝓝 fun _ => .single b) :=
  (isStrict_sameSide b).eventually_tendsto

-- A profile in which a player mixes does not resist mutants.
example {x : sameSide.mixedExtension.Profile} (hx : ∀ b, x 0 ≠ .single b) :
    ¬sameSide.toClassGame.ResistsMutants (fun _ => 1) x := fun h => by
  obtain ⟨a, -, rfl⟩ := (StrategicGame.resistsMutants_toClassGame_iff fun _ => one_pos).1 h
  exact hx (a 0) rfl

-- In each finite congestion game, the best response dynamics have a path from each start, and all
-- limit points of a path are equilibria.
example {N R : Type*} [Fintype N] [DecidableEq N] [DecidableEq R] (G : CongestionGame N R ℝ)
    [∀ i, Finite (G.toStrategicGame.strategy i)] (p : G.toStrategicGame.mixedExtension.Profile) :
    ∃ y, G.toStrategicGame.toClassGame.IsBestResponsePath y ∧ y 0 = p ∧
      ∀ z, MapClusterPt z atTop y → G.toStrategicGame.mixedExtension.IsNashEquilibrium z := by
  obtain ⟨y, hy, hy₀⟩ := StrategicGame.exists_isBestResponsePath_toClassGame p
  exact ⟨y, hy, hy₀, fun z hz =>
    (StrategicGame.isWeightedPotential_one_iff.2
      G.isExactPotential_rosenthalPotential).isNashEquilibrium_of_mapClusterPt
        (w := fun _ => (1 : ℝ)) (fun _ => one_pos) hy hz⟩

-- The same holds for fictitious play in continuous time.
example {N R : Type*} [Fintype N] [DecidableEq N] [DecidableEq R] (G : CongestionGame N R ℝ)
    [∀ i, Finite (G.toStrategicGame.strategy i)] {x : ℝ → G.toStrategicGame.mixedExtension.Profile}
    (hx : G.toStrategicGame.toClassGame.IsFictitiousPlayPath x)
    {z : G.toStrategicGame.mixedExtension.Profile} (hz : MapClusterPt z atTop x) :
    G.toStrategicGame.mixedExtension.IsNashEquilibrium z :=
  (StrategicGame.isWeightedPotential_one_iff.2
    G.isExactPotential_rosenthalPotential).isNashEquilibrium_of_isFictitiousPlayPath
      (w := fun _ => (1 : ℝ)) (fun _ => one_pos) hx hz

-- A finite game without an equilibrium in pure actions has no asymptotically stable profile.
example {N : Type*} [Fintype N] [DecidableEq N] {G : StrategicGame N ℝ}
    [∀ i, Finite (G.strategy i)] (h : ∀ a, ¬G.IsNashEquilibrium a) (p : G.mixedExtension.Profile) :
    ¬G.IsAsymptoticallyStable p := fun hp => by
  obtain ⟨a, ha, -⟩ := StrategicGame.isAsymptoticallyStable_iff.1 hp
  exact h a ha.isNashEquilibrium

-- A path that is at an equilibrium at some time was always there.
example {N : Type*} [Fintype N] [DecidableEq N] {G : StrategicGame N ℝ}
    [∀ i, Finite (G.strategy i)] {y : ℝ → G.mixedExtension.Profile} (hy : G.IsReplicatorPath y)
    {p : G.mixedExtension.Profile} (hp : G.IsReplicatorPath fun _ => p) {s t : ℝ} (hs : 0 ≤ s)
    (ht : 0 ≤ t) (h : y s = p) : y t = p :=
  hy.eq_of_eq hp hs ht h

-- In a congestion game with two users, the average strategies of the replicator dynamics come close
-- to equilibria.
example {N R : Type*} [Fintype N] [DecidableEq N] [DecidableEq R] (G : CongestionGame N R ℝ)
    [∀ i, Finite (G.toStrategicGame.strategy i)] (hN : Fintype.card N = 2)
    {y : ℝ → G.toStrategicGame.mixedExtension.Profile} (hy : G.toStrategicGame.IsReplicatorPath y)
    (h₀ : ∀ i c, 0 < (y 0 i).weights c) {z : G.toStrategicGame.mixedExtension.Profile}
    (hz : MapClusterPt z atTop (StrategicGame.averageStrategy y)) :
    G.toStrategicGame.mixedExtension.IsNashEquilibrium z :=
  (StrategicGame.isWeightedPotential_one_iff.2
    G.isExactPotential_rosenthalPotential).isNashEquilibrium_of_averageStrategy
      (w := fun _ => (1 : ℝ)) (fun _ => one_pos) hN hy h₀ hz

-- The beliefs in fictitious play of a finite game are fictitious play of the classes. So their limit
-- points are invariant for the best response dynamics.
example {N : Type*} [Fintype N] [DecidableEq N] {G : StrategicGame N ℝ}
    [∀ i, Fintype (G.strategy i)] {s : ℕ → G.Profile} (hs : G.IsFictitiousPlay s)
    {z : G.mixedExtension.Profile} (hz : MapClusterPt z atTop (G.beliefs s)) :
    ∃ y : ℝ → G.mixedExtension.Profile, y 0 = z ∧ (∀ r, MapClusterPt (y r) atTop (G.beliefs s)) ∧
      ∀ r, G.toClassGame.IsBestResponsePath fun t => y (t + r) := by
  have h : G.toClassGame.IsRoundPlay (G.beliefs s) := fun t i =>
    ⟨.single (s (t + 1) i), fun q => by
      rw [StrategicGame.iConvexComb_payoff_toClassGame,
        StrategicGame.iConvexComb_payoff_toClassGame]
      exact hs t i q, fun a => by
      have h₁ := StrategicGame.iConvexComb_beliefs_succ s t i fun b =>
        (StdSimplex.single b : StdSimplex ℝ (G.strategy i)).weights a
      simpa only [MathlibExtras.iConvexComb_weights_single] using h₁⟩
  exact h.exists_forall_mapClusterPt StrategicGame.isLipschitzOnStates_payoff_toClassGame hz

-- Two agents want to use the same channel. The average payoff never falls in rounds, and if the states
-- converge from a start with all channels in use, then the limit is an equilibrium.
example [Fintype A] [DecidableEq A] {x z : StdSimplex ℝ A} (hx : ∀ a, 0 < x.weights a) :
    let u : A → A → ℝ := fun a b => if a = b then 1 else 0
    have hκ : ∀ a b, 0 < 1 + u a b := fun a b => by simp only [u]; split_ifs <;> norm_num
    let S := (matching u).replicatorStep 1 (add_payoff_matching_pos hκ)
    (matching u).groupPayoff x x ≤ (matching u).groupPayoff (S x) (S x) ∧
      (Tendsto (fun t => S^[t] x) atTop (𝓝 z) → (matching u).IsNashEquilibrium z) := by
  intro u hκ S
  exact ⟨groupPayoff_le_replicatorStep hκ (fun a b => by simp only [u, eq_comm]) x,
    isNashEquilibrium_of_tendsto_iterate _ (continuous_payoff_matching u) hx⟩

-- One group chooses between actions, and more users make an action worse. Then the target projection
-- dynamics converge to the only equilibrium.
example {B : Type*} [Fintype B] [Nonempty B] (r : B → ℝ) {y : ℝ → Unit → StdSimplex ℝ B}
    (hy : (ClassGame.mk fun x (_ : Unit) (b : B) => r b - (x ()).weights b).IsTargetPath
      (fun _ => 1) y) : ∃ p, Tendsto y atTop (𝓝 p) := by
  let G : ClassGame Unit fun _ => B := ⟨fun x _ b => r b - (x ()).weights b⟩
  have hG : G.HasAffinePayoffs := fun _ b =>
    ⟨r b, fun _ a => -(StdSimplex.single a : StdSimplex ℝ B).weights b, fun x => by
      simp only [Finset.univ_unique, Finset.sum_singleton, MathlibExtras.iConvexComb_eq_univ_sum,
        mul_neg, Finset.sum_neg_distrib]
      rw [← MathlibExtras.iConvexComb_eq_univ_sum, MathlibExtras.iConvexComb_weights_single]
      rfl⟩
  obtain ⟨p, hp⟩ := G.exists_isNashEquilibrium fun θ a => (hG.isLipschitzOnStates θ a).continuous
  refine ⟨p, hy.tendsto_of_isContractive (w := fun _ => 1) hG (fun _ => one_pos)
    (fun _ => zero_le_one) (fun x q hxq => ?_) hp⟩
  have h : ∃ b, (q ()).weights b ≠ (x ()).weights b := by
    by_contra! h
    exact hxq (funext fun _ => StdSimplex.weights_inj.1 (Finsupp.ext fun b => (h b).symm))
  obtain ⟨b, hb⟩ := h
  have h₁ : G.attraction (fun _ => 1) x q =
      -∑ b, ((q ()).weights b - (x ()).weights b) ^ 2 := by
    simp only [ClassGame.attraction, MathlibExtras.iConvexComb_eq_univ_sum, Finset.univ_unique,
      Finset.sum_singleton, one_mul, G]
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun b _ => by
      change _ * (r b - (q ()).weights b) - _ - _ = _
      ring
  rw [h₁, neg_lt_zero]
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _)
    ⟨b, Finset.mem_univ b, (sq_pos_of_ne_zero (sub_ne_zero.2 hb))⟩

-- With mistakes, the players of a congestion game come close to logit equilibria.
example {N R : Type*} [Fintype N] [DecidableEq N] [DecidableEq R] (G : CongestionGame N R ℝ)
    [∀ i, Fintype (G.toStrategicGame.strategy i)] [∀ i, Nonempty (G.toStrategicGame.strategy i)]
    {η : N → ℝ} (hη : ∀ i, 0 < η i) {y : ℝ → G.toStrategicGame.mixedExtension.Profile}
    (hy : G.toStrategicGame.toClassGame.IsLogitPath η y)
    {μ : G.toStrategicGame.mixedExtension.Profile} (hμ : MapClusterPt μ atTop y) :
    G.toStrategicGame.IsLogitEquilibrium η μ :=
  (StrategicGame.isWeightedPotential_one_iff.2
    G.isExactPotential_rosenthalPotential).isLogitEquilibrium_of_mapClusterPt
      (w := fun _ => (1 : ℝ)) (fun _ => one_pos) hη hy hμ

end Players

section PlayingTheField

-- Strategies are numbers from `-1` to `1`, and each agent wants to use the mean of the population,
-- divided by two. Then mutants cannot enter if all others use zero.
example : FieldGame.HasUniformInvasionBarrier (V := ℝ)
    ⟨Set.Icc (-1) 1, fun r p q ε => -(r - ((1 - ε) * p + ε * q) / 2) ^ 2⟩ 0 := by
  refine FieldGame.IsStrictEquilibrium.hasUniformInvasionBarrier ⟨by simp, fun q _ hq => ?_⟩
    (convex_Icc _ _) (R := {-1, 1}) (Set.toFinite _).isCompact ?_ (by simp) (fun q hq => ?_)
    (fun r q => by simp) (fun r ε => by simp) (fun r _ q _ => ?_) fun r hr => Or.inr ?_
  · simpa using pow_pos (abs_pos.2 hq) 2
  · rintro r (rfl | rfl) <;> norm_num
  · rcases le_total q 0 with h | h
    · exact ⟨-1, by simp, -q, ⟨by linarith, by linarith [hq.1]⟩, by simp⟩
    · exact ⟨1, by simp, q, ⟨h, hq.2⟩, by simp⟩
  · exact ContDiff.contDiffAt (by fun_prop)
  · rcases hr with rfl | rfl <;> simp

end PlayingTheField

section ContinuousStability

/-- Each agent wants to be close to a point between the target `θ` and the mean of the others. -/
private noncomputable def followers (θ : ℝ) : FieldGame ℝ :=
  ⟨Set.univ, fun r p q ε => -(r - (θ + ((1 - ε) * p + ε * q)) / 2) ^ 2⟩

private theorem invasionSlope_followers (θ r : ℝ) : (followers θ).invasionSlope r = θ - r := by
  have h : HasDerivAt (fun q => (followers θ).payoff q r r 0)
      (-(2 * (r - (θ + r) / 2))) r := by
    simpa [followers] using (((hasDerivAt_id r).sub_const ((θ + r) / 2)).fun_pow 2).fun_neg
  rw [FieldGame.invasionSlope, h.deriv]
  ring

-- If the target moves a little from zero, then the population follows.
example : ∃ δ > 0, ∀ ε > 0, ∀ᶠ θ in 𝓝 (0 : ℝ), ∃ p, |p| < ε ∧
    (followers θ).IsContinuouslyStable p ∧
      ∀ x, (followers θ).IsAdaptivePath x → |x 0| ≤ δ → Tendsto x atTop (𝓝 p) := by
  obtain ⟨c, hc, δ, hδ, h⟩ := FieldGame.exists_track (F := followers) (θ₀ := 0) (p := 0)
    (Eventually.of_forall fun _ => Set.mem_univ _)
    (ContDiff.contDiffAt (by simp only [followers]; fun_prop))
    (by simp [invasionSlope_followers]) (by simp [funext (invasionSlope_followers 0)])
  refine ⟨δ, hδ, fun ε hε => (h ε hε).mono fun θ ⟨p, hp, hstable, hpath⟩ =>
    ⟨p, by simpa using hp, hstable, fun x hx hx₀ => ?_⟩⟩
  have hexp : Tendsto (fun t => |x 0 - p| * Real.exp (-c * t)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hc))).const_mul |x 0 - p|
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
    ((eventually_ge_atTop 0).mono fun t ht => ?_) hexp)
  exact hpath x hx (by simpa using hx₀) t ht

end ContinuousStability

section CommonBarrier

-- With two actions, let `r` be the probability of the first one, and let `d x` be its advantage in
-- the state `x`. If `p` is evolutionarily stable, then there is one bound for all mutants.
example {d : ℝ → ℝ} (hd : Continuous d) {p : ℝ}
    (h : (FieldGame.ofShort (Set.Icc 0 1) fun r x => r * d x).IsEvolutionarilyStable p) :
    (FieldGame.ofShort (Set.Icc 0 1) fun r x => r * d x).HasUniformInvasionBarrier p :=
  h.hasUniformInvasionBarrier_Icc
    (fun x _ => ((LinearMap.mulRight ℝ (d x)).convexOn (convex_Icc 0 1)))
    fun _ _ => (continuous_const.mul hd).continuousWithinAt

end CommonBarrier

section Genes

-- Let there be only one place for genes, with the variants `false` and `true`. At the start, all
-- genes are `false`. Then the only gene matters, so every new gene leads back to `p`.
example {w : Fin 2 → Fin 2 → ℝ} (hw : ∀ a b, 0 < w a b) {p : StdSimplex ℝ (Fin 2)}
    (hp : (matching w).ResistsMutants p) (u v : StdSimplex ℝ (Fin 2)) :
    (GeneModel.twoClass hw (c := 0) (by norm_num) true p u v).IsStableAt
      (StdSimplex.single (false, ())) :=
  (GeneModel.resistsMutants_iff_forall_isStableAt hw _ (by simp [GeneModel.alleleShare])).1 hp u v

end Genes
