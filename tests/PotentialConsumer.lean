import GameTheoryLib.NormalForm.Potential
import Mathlib.Tactic.Linarith

open GameTheoryLib GameTheoryLib.MathlibExtras

section BasicAndExact

variable {N U V : Type*} [DecidableEq N] {G : StrategicGame N U} {Φ : G.Profile → V}

example [Finite G.Profile] [Nonempty G.Profile] [LinearOrder U] [Preorder V]
    (h : G.IsGeneralizedOrdinalPotential Φ) : ∃ σ, G.IsNashEquilibrium σ :=
  h.exists_isNashEquilibrium

example [AddCommGroup U] :
    G.IsExactPotentialGame ↔
      ∀ (σ : G.Profile) (i j : N), i ≠ j → ∀ (a : G.strategy i) (b : G.strategy j),
        (G.payoff (StrategicGame.deviate σ i a) i - G.payoff σ i) +
          (G.payoff (StrategicGame.deviate (StrategicGame.deviate σ i a) j b) j -
            G.payoff (StrategicGame.deviate σ i a) j) +
          (G.payoff (StrategicGame.deviate σ j b) i -
            G.payoff (StrategicGame.deviate (StrategicGame.deviate σ i a) j b) i) +
          (G.payoff σ j - G.payoff (StrategicGame.deviate σ j b) j) = 0 :=
  G.isExactPotentialGame_iff_four_cycle

example [AddCommGroup U] (Φ : G.Profile → U) :
    G.IsExactPotential Φ ↔ ∃ Q : N → G.Profile → U,
      (∀ i σ (a : G.strategy i), Q i (StrategicGame.deviate σ i a) = Q i σ) ∧
        ∀ σ i, G.payoff σ i = Φ σ + Q i σ :=
  G.isExactPotential_iff_exists_dummy

-- If each payoff depends only on the player's own action, there is an exact potential, also with
-- infinitely many players.
example {N U : Type*} [DecidableEq N] [AddCommGroup U] {S : N → Type*} (P : ∀ i, S i → U) :
    (StrategicGame.mk S fun σ i => P i (σ i)).IsExactPotentialGame :=
  StrategicGame.isExactPotentialGame_of_interaction
    (G := StrategicGame.mk S fun σ i => P i (σ i)) (I := fun i => {{i}})
    (Φ := fun T σ => ∑ i ∈ T, if T = {i} then P i (σ i) else 0)
    (fun T σ τ h => Finset.sum_congr rfl fun i hi => by rw [h i hi])
    (fun i T hi hT => funext fun σ => Finset.sum_eq_zero fun j _ => ite_eq_right fun hj => by
      rw [hj, Finset.mem_singleton] at hi
      subst hi
      exact hT (Finset.mem_singleton.mpr hj))
    fun σ i => by simp

-- If each payoff depends only on the player's own action, the terms are easy to write down.
example {N U : Type*} [DecidableEq N] [Fintype N] [AddCommGroup U] {S : N → Type*}
    (P : ∀ i, S i → U) :
    (StrategicGame.mk S fun σ i => P i (σ i)).IsExactPotentialGame :=
  StrategicGame.isExactPotentialGame_iff_exists_interaction.mpr
    ⟨fun T σ => ∑ i, if T = {i} then P i (σ i) else 0,
      fun T σ τ h => Finset.sum_congr rfl fun i _ => by
        split_ifs with hT
        · rw [h i (by simp [hT])]
        · rfl,
      fun σ i => by
        rw [Finset.sum_comm]
        simp [Finset.sum_ite_eq']⟩

end BasicAndExact

section Perturbation

variable {N : Type*} [DecidableEq N] {G : StrategicGame N ℝ}
  {v : G.Profile → N → ℝ} {ε δ : ℝ} {d : N → ℝ}

example {p : G.Profile} (h : G.IsApproxNashEquilibrium ε p)
    (hd : ∀ q i, |v q i - G.payoff q i| ≤ d i) (i : N) (a : G.strategy i) :
    v (StrategicGame.deviate p i a) i ≤ v p i + (2 * d i + ε) := by
  simpa only [two_nsmul, two_mul] using h.perturb_player hd i a

example {p : G.Profile} (h : G.IsApproxNashEquilibrium ε p)
    (hd : ∀ q i, |v q i - G.payoff q i| ≤ δ) :
    (StrategicGame.mk G.strategy v).IsApproxNashEquilibrium (2 * δ + ε) p := by
  simpa only [two_nsmul, two_mul] using h.perturb hd

variable [Fintype N] {μ : G.mixedExtension.Profile}

example (hd : ∀ q i, |v q i - G.payoff q i| ≤ d i) (i : N) :
    |(StrategicGame.mk G.strategy v).expectedPayoff μ i - G.expectedPayoff μ i| ≤ d i :=
  StrategicGame.abs_expectedPayoff_sub_le (H := G) hd μ i

example (h : G.mixedExtension.IsApproxNashEquilibrium ε μ)
    (hd : ∀ q i, |v q i - G.payoff q i| ≤ d i) (i : N) (a : MixedStrategy (G.strategy i)) :
    (StrategicGame.mk G.strategy v).expectedPayoff (Function.update μ i a) i ≤
      (StrategicGame.mk G.strategy v).expectedPayoff μ i + (2 * d i + ε) :=
  StrategicGame.IsApproxNashEquilibrium.perturb_mixed_player (H := G) h hd i a

example (h : G.mixedExtension.IsApproxNashEquilibrium ε μ)
    (hd : ∀ q i, |v q i - G.payoff q i| ≤ δ) :
    (StrategicGame.mk G.strategy v).mixedExtension.IsApproxNashEquilibrium (2 * δ + ε) μ :=
  StrategicGame.IsApproxNashEquilibrium.perturb_mixed (H := G) h hd

end Perturbation

section WeightedOrdinalAndBestResponse

variable {N U : Type*} [DecidableEq N]

example {G : StrategicGame N ℝ} {w : N → ℝ} {Φ : G.Profile → ℝ}
    (h : G.IsWeightedPotential w Φ) (hw : ∀ i, 0 < w i) :
    G.IsOrdinalPotential Φ :=
  h.isOrdinalPotential hw

example [LinearOrder U] {G : StrategicGame N U} [Finite G.Profile]
    (h : G.HasNoWeakImprovementCycle) : G.IsOrdinalPotentialGame ℕ :=
  ⟨_, h.isOrdinalPotential_ncard⟩

example [LinearOrder U] {V : Type*} [LinearOrder V] {G : StrategicGame N U}
    {Φ : G.Profile → V} [Finite G.Profile] [Nonempty G.Profile]
    (h : G.IsPseudoPotential Φ) : ∃ σ, G.IsNashEquilibrium σ :=
  h.exists_isNashEquilibrium

end WeightedOrdinalAndBestResponse

section BestResponsePlay

open Filter

-- With an exact potential, every limit of best replies in turns is an equilibrium.
example {N : Type*} [Finite N] [DecidableEq N] {G : StrategicGame N ℝ}
    [∀ i, TopologicalSpace (G.strategy i)] [∀ i, CompactSpace (G.strategy i)]
    [∀ i, T2Space (G.strategy i)] {Φ : G.Profile → ℝ} (hΦ : G.IsExactPotential Φ)
    (hc : Continuous Φ)
    (huniq : ∀ σ i (a b : G.strategy i), G.IsBestResponse σ i a → G.IsBestResponse σ i b → a = b)
    {p : ℕ → G.Profile} {m : ℕ → N} {B : ℕ} (hp : G.IsTurnPlay p m B) {σ : G.Profile}
    (hσ : Tendsto p atTop (nhds σ)) : G.IsNashEquilibrium σ :=
  hp.isNashEquilibrium_of_mapClusterPt hΦ.isOrdinalPotential.isBestResponsePotential hc huniq
    hσ.mapClusterPt

end BestResponsePlay

section MovingCosts

open StrategicGame

-- Two players with the losses `f i (x i) + β t * g x` change their actions in turns. If the weights
-- `β t` go down and `g` is not negative, then the costs of the changes have a finite sum.
example {S : Bool → Type*} {f : ∀ i, S i → ℝ} {g : (∀ i, S i) → ℝ} {β : ℕ → ℝ} {A : ℝ}
    {c : ℕ → ∀ i, S i → S i → ℝ} (hf : ∀ i a, A ≤ f i a) (hg : ∀ x, 0 ≤ g x) (hβ₀ : ∀ t, 0 ≤ β t)
    (hβ : ∀ t, β (t + 1) ≤ β t) (h₀ : ∀ t i a, c t i a a = 0) (hc : ∀ t i a b, 0 ≤ c t i a b)
    {p : ℕ → ∀ i, S i}
    (hp : IsCostlyPlay (fun t x i => -(f i (x i) + β t * g x)) c p Nat.bodd) :
    Summable fun t => c t t.bodd (p t t.bodd) (p (t + 1) t.bodd) := by
  refine hp.summable_cost (Φ := fun t x => -(f false (x false) + f true (x true) + β t * g x))
    (M := -(A + A)) (fun t x i a => ?_) h₀ hc (fun t => ?_) fun t => ?_
  · cases i <;> simp [deviate] <;> ring
  · linarith [mul_le_mul_of_nonneg_right (hβ t) (hg (p (t + 1)))]
  · linarith [hf false (p t false), hf true (p t true), mul_nonneg (hβ₀ t) (hg (p t))]

-- Without `0 ≤ g x`, this is false. One player has the payoff `a` and pays the square of each
-- change. Then each change costs `1 / 4`.
example : ∃ p : ℕ → Unit → ℝ,
    IsCostlyPlay (fun _ x _ => x ()) (fun _ _ (a b : ℝ) => (b - a) ^ 2) p (fun _ => ()) ∧
      ¬Summable fun t => (p (t + 1) () - p t ()) ^ 2 := by
  refine ⟨fun t _ => t / 2, ⟨fun t a => ?_, fun t j hj => (hj rfl).elim⟩, fun h => ?_⟩
  · simp only [Function.update_self, Nat.cast_add, Nat.cast_one]
    nlinarith [sq_nonneg (a - (t + 1) / 2)]
  · have := h.tendsto_atTop_zero
    have h' : (fun t : ℕ => (((t + 1 : ℕ) : ℝ) / 2 - t / 2) ^ 2) = fun _ => 1 / 4 := by
      funext t
      push_cast
      ring
    rw [h'] at this
    norm_num at this

end MovingCosts

section CongestionConcaveCrossAndApprox

example {N R C : Type*} [Fintype N] [DecidableEq N] [DecidableEq R] [AddCommGroup C]
    (G : CongestionGame N R C) :
    G.toStrategicGame.IsExactPotential G.rosenthalPotential :=
  G.isExactPotential_rosenthalPotential

example {N : Type*} [Finite N] [DecidableEq N] {E : N → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    {G : ConstrainedGame N E ℝ} {P : PiLp 2 E → ℝ}
    (hP : G.toStrategicGame.IsOrdinalPotential fun σ => P (G.profileEquiv σ))
    (hconc : ConcaveOn ℝ G.feasible P) (σ : G.toStrategicGame.Profile)
    (hd : DifferentiableWithinAt ℝ P G.feasible (G.profileEquiv σ).val) :
    G.toStrategicGame.IsNashEquilibrium σ ↔
      IsMaxOn P G.feasible (G.profileEquiv σ).val :=
  ConstrainedGame.isNashEquilibrium_iff_isMaxOn_potential hP hconc σ hd

example {N : Type*} [Fintype N] [DecidableEq N] {E : N → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    {G : ConstrainedGame N E ℝ} (hconv : ∀ i, Convex ℝ (G.actions i))
    (hopen : ∀ i, IsOpen (G.actions i))
    (hsmooth : ∀ i, ContDiffOn ℝ 2 (fun x : ∀ j, E j => G.payoff x i) (Set.univ.pi G.actions)) :
    G.toStrategicGame.IsExactPotentialGame ↔
      ∀ x ∈ Set.univ.pi G.actions, ∀ i j (a : E i) (b : E j),
        fderiv ℝ (fderiv ℝ fun y => G.payoff y i) x (Pi.single j b) (Pi.single i a) =
          fderiv ℝ (fderiv ℝ fun y => G.payoff y j) x (Pi.single i a) (Pi.single j b) :=
  ConstrainedGame.isExactPotentialGame_iff_cross_derivatives hconv hopen hsmooth

example {N : Type*} [DecidableEq N] {G : StrategicGame N ℝ} {Φ : G.Profile → ℝ}
    [Nonempty G.Profile] (h : G.IsExactPotential Φ) (hb : BddAbove (Set.range Φ))
    {ε : ℝ} (hε : 0 < ε) : ∃ σ, G.IsApproxNashEquilibrium ε σ :=
  h.exists_isApproxNashEquilibrium hb hε

end CongestionConcaveCrossAndApprox

section PriceOfAnarchy

variable {N R K : Type*} [Fintype N] [DecidableEq N] [DecidableEq R] [Field K] [LinearOrder K]
    [IsStrictOrderedRing K]

-- When costs ignore the load, every equilibrium is optimal.
example (G : CongestionGame N R K) (c : R → K) (hc : ∀ r n, G.cost r n = c r)
    {σ τ : ∀ i, G.strategy i} (hσ : G.toStrategicGame.IsNashEquilibrium σ) :
    G.socialCost σ ≤ G.socialCost τ := by
  have h : G.toStrategicGame.IsSmooth G.socialCost 1 0 :=
    G.isSmooth_of_forall_load (fun r m n _ => by rw [hc, hc]) fun r x y => by simp [hc]
  simpa using (h τ).mul_le_of_isNashEquilibrium (G.socialCost_toStrategicGame σ).ge hσ

-- Every cost equals the load, as in the original papers.
example (G : CongestionGame N R K) (hc : ∀ r n, G.cost r n = n)
    [Finite G.toStrategicGame.Profile] [Nonempty G.toStrategicGame.Profile]
    (τ : ∀ i, G.strategy i) :
    (∀ σ, G.toStrategicGame.IsNashEquilibrium σ → G.socialCost σ ≤ 5 / 2 * G.socialCost τ) ∧
      ∃ σ, G.toStrategicGame.IsNashEquilibrium σ ∧ G.socialCost σ ≤ 8 / 5 * G.socialCost τ := by
  have hG : G.HasAffineCosts := fun r => ⟨1, 0, zero_le_one, le_rfl, fun n => by simp [hc]⟩
  obtain ⟨σ, hσ, h⟩ := hG.exists_isNashEquilibrium_socialCost_le
  exact ⟨fun _ hσ => hG.socialCost_le_of_isNashEquilibrium hσ τ, σ, hσ, h τ⟩

-- The constant 5/2 also covers mixed equilibria.
example {G : CongestionGame N R ℝ} (hG : G.HasAffineCosts)
    {p : G.toStrategicGame.mixedExtension.Profile}
    (hp : G.toStrategicGame.mixedExtension.IsNashEquilibrium p) (τ : ∀ i, G.strategy i) :
    (independentProduct p).iConvexComb G.socialCost ≤ 5 / 2 * G.socialCost τ := by
  have h := (hG.isSmooth τ).mul_iConvexComb_le_of_isNashEquilibrium
    (fun σ => (G.socialCost_toStrategicGame σ).ge) hp
  linarith

-- The constant 5/2 also covers coarse correlated equilibria.
example {G : CongestionGame N R ℝ} (hG : G.HasAffineCosts)
    {ν : Convexity.StdSimplex ℝ G.toStrategicGame.Profile} (hν : G.toStrategicGame.IsApproxCCE ν 0)
    (τ : ∀ i, G.strategy i) : ν.iConvexComb G.socialCost ≤ 5 / 2 * G.socialCost τ := by
  simpa using hG.iConvexComb_socialCost_le hν τ

end PriceOfAnarchy

section MixedPotential

variable {N : Type*} [Fintype N] [DecidableEq N] {G : StrategicGame N ℝ} {Φ : G.Profile → ℝ}

-- Exact potentials pass to mixed strategies, also for infinite action sets.
example (hΦ : G.IsExactPotential Φ) {μ : G.mixedExtension.Profile}
    (hmax : ∀ ν, G.expectedValue Φ ν ≤ G.expectedValue Φ μ) :
    G.mixedExtension.IsNashEquilibrium μ :=
  (hΦ.mixedExtension.isOrdinalPotential.isNashEquilibrium_iff μ).mpr fun _ _ => hmax _

-- Without an exact potential, mixed strategies do not help.
example (h : ¬ G.IsExactPotentialGame) : ¬ G.mixedExtension.IsExactPotentialGame :=
  StrategicGame.isExactPotentialGame_mixedExtension_iff.not.mpr h

-- The weights of the players stay the same.
example {w : N → ℝ} (h : ∃ U, G.mixedExtension.IsWeightedPotential w U) :
    ∃ Φ, G.IsWeightedPotential w Φ :=
  StrategicGame.exists_isWeightedPotential_mixedExtension_iff.mp h

end MixedPotential

section LogitPlay

open Convexity StrategicGame

-- If all players get the same payoff, then the best profile is an equilibrium, and the law of the play
-- with mistakes has a limit.
example {N : Type*} [DecidableEq N] [Fintype N] {G : StrategicGame N ℝ}
    [∀ i, Fintype (G.strategy i)] [∀ i, Nonempty (G.strategy i)] {f : G.Profile → ℝ}
    (hf : ∀ σ i, G.payoff σ i = f σ) {σ : G.Profile} (hσ : ∀ τ, f τ ≤ f σ) {m : StdSimplex ℝ N}
    (hm : ∀ i, 0 < m.weights i) (p : StdSimplex ℝ G.Profile) (τ : G.Profile) :
    G.IsNashEquilibrium σ ∧ Filter.Tendsto (fun n => (G.logitLaw 1 m p n).weights τ) Filter.atTop
      (nhds ((gibbs 1 f).weights τ)) := by
  have h : G.IsExactPotential f := fun σ i a => by rw [hf, hf]
  exact ⟨h.isNashEquilibrium_of_forall_le hσ, h.tendsto_logitLaw 1 hm p τ⟩

end LogitPlay

section LogitTime

open Convexity StrategicGame

-- If nobody has an influence on the others, then `K * log (K / ε)` steps are enough.
example {N : Type*} [DecidableEq N] [Fintype N] {G : StrategicGame N ℝ}
    [∀ i, Fintype (G.strategy i)] [∀ i, Nonempty (G.strategy i)]
    (hG : ∀ i j, j ≠ i → ∀ (σ : G.Profile) (b : G.strategy j),
      G.payoff (deviate σ j b) i = G.payoff σ i)
    {m : StdSimplex ℝ N} (hm : ∀ i, m.weights i = 1 / Fintype.card N) {η ε : ℝ} (hη : 0 < η)
    (hε : 0 < ε) {n : ℕ} (hn : Fintype.card N * Real.log (Fintype.card N / ε) ≤ n)
    (p q : StdSimplex ℝ G.Profile) (s : Finset G.Profile) :
    |∑ σ ∈ s, (G.logitLaw η m p n).weights σ - ∑ σ ∈ s, (G.logitLaw η m q n).weights σ| ≤ ε := by
  have h : G.HasInfluence 0 := fun i j hij σ b a a' => by
    have h (a : G.strategy i) : deviate (deviate σ j b) i a = deviate (deviate σ i a) j b :=
      Function.update_comm hij b a σ
    simp [h, hG i j hij]
  exact h.abs_sum_logitLaw_sub_le hη (c := 0) (by simp) one_pos hm hε (by simpa using hn) p q s

end LogitTime
