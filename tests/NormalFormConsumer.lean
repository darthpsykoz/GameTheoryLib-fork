import GameTheoryLib.NormalForm
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Connected.PathConnected

open GameTheoryLib GameTheoryLib.MathlibExtras

example {N U : Type*} [DecidableEq N] [LinearOrder U]
    (G : StrategicGame N U) [∀ i, Fintype (G.strategy i)]
    (h : G.IsDominanceSolvable) :
    ∃! σ : G.Profile, ¬ ∃ τ, G.Improves σ τ := by
  simpa only [StrategicGame.isNashEquilibrium_iff_no_improvement] using
    StrategicGame.existsUnique_isNashEquilibrium_of_dominanceSolvable h

example {A B U : Type*} {G₁ G₂ : TwoPlayerGame A B U}
    (h₁ : ∀ a b, G₁.payoff₁ a b = G₂.payoff₁ a b)
    (h₂ : ∀ a b, G₁.payoff₂ a b = G₂.payoff₂ a b) : G₁ = G₂ := by
  ext a b
  · exact h₁ a b
  · exact h₂ a b

example {U W C : Type*} {G₁ G₂ : ZeroSumGame U W C}
    (h : ∀ u w, G₁.cost u w = G₂.cost u w) : G₁ = G₂ := by
  ext u w
  exact h u w

section Potential

variable {N U V : Type*} [DecidableEq N] {G : StrategicGame N U} {Φ : G.Profile → V}

example [AddGroup U] [LT U] [AddRightStrictMono U] (h : G.IsExactPotentialGame) :
    G.IsOrdinalPotentialGame U :=
  h.isOrdinalPotentialGame

example [LinearOrder U] [LinearOrder V] (h : G.IsOrdinalPotential Φ)
    {σ : G.Profile} (hmax : ∀ τ, Φ τ ≤ Φ σ) : G.IsNashEquilibrium σ :=
  (h.isNashEquilibrium_iff σ).mpr fun _ _ => hmax _

-- Infinitely many players, each with a compact action space.
example [LinearOrder U] [LinearOrder V] [TopologicalSpace V] [OrderTopology V]
    [∀ i, TopologicalSpace (G.strategy i)]
    [∀ i, CompactSpace (G.strategy i)] [Nonempty G.Profile] (h : G.IsOrdinalPotential Φ)
    (hc : Continuous Φ) : ∃ σ, ¬ ∃ τ, G.Improves σ τ := by
  simpa only [StrategicGame.isNashEquilibrium_iff_no_improvement] using
    h.isGeneralizedOrdinalPotential.exists_isNashEquilibrium_of_upperSemicontinuous
      hc.upperSemicontinuous

variable [Finite G.Profile] [Preorder V]

example [LT U] (h : G.IsOrdinalPotential Φ) {n : ℕ} (p : Fin (n + 1) → G.Profile)
    (hp : ∀ i : Fin n, G.Improves (p i.castSucc) (p i.succ)) : n < Nat.card G.Profile :=
  h.isGeneralizedOrdinalPotential.length_lt_card p hp

example [LT U] (h : G.IsGeneralizedOrdinalPotential Φ) (p : ℕ → G.Profile) :
    ¬ ∀ n, G.Improves (p n) (p (n + 1)) :=
  fun hp => h.no_infinite_improvement_path ⟨p, hp⟩

variable [LinearOrder U]

-- A path from a specified start reaches equilibrium by the last possible move.
example (h : G.IsOrdinalPotential Φ) (σ : G.Profile) :
    ∃ p, p 0 = σ ∧ G.IsMaximalImprovementPath p ∧
      G.IsNashEquilibrium (p (Nat.card G.Profile - 1)) := by
  obtain ⟨p, hstart, hp⟩ := G.exists_maximalImprovementPath σ
  obtain ⟨n, hn, hne, htail⟩ := h.isGeneralizedOrdinalPotential.converges hp
  exact ⟨p, hstart, hp, (htail _ (Nat.le_sub_one_of_lt hn)).symm ▸ hne⟩

example [Nonempty G.Profile] (h : G.IsOrdinalPotentialGame V) :
    ∃ σ, G.IsNashEquilibrium σ := by
  obtain ⟨Φ, hΦ⟩ := h
  exact hΦ.isGeneralizedOrdinalPotential.exists_isNashEquilibrium

end Potential

section ExactPotential

variable {N U : Type*} [DecidableEq N] [AddCommGroup U] {G : StrategicGame N U}

-- Fixing the value at one profile determines the potential, even with infinite action sets.
example [Finite N] {Φ Ψ : G.Profile → U} (hΦ : G.IsExactPotential Φ) (hΨ : G.IsExactPotential Ψ)
    (σ : G.Profile) (h : Φ σ = Ψ σ) : Φ = Ψ := by
  obtain ⟨c, hc⟩ := hΦ.exists_eq_add_const hΨ
  have h0 : c = 0 := by simpa [h] using hc σ
  funext τ
  rw [hc τ, h0, add_zero]

-- A single player has no four-cycle to check.
example (G : StrategicGame Unit U) : G.IsExactPotentialGame :=
  StrategicGame.isExactPotentialGame_iff_four_cycle.mpr fun _ _ _ h => absurd rfl h

-- With infinitely many players, each paid their own action, the sum of all payoffs
-- need not exist, but an exact potential still does.
example : StrategicGame.IsExactPotentialGame
    { strategy := fun _ : ℕ => ℤ, payoff := fun σ i => σ i } := by
  rw [StrategicGame.isExactPotentialGame_iff_four_cycle]
  intro σ i j hij a b
  simp only [StrategicGame.deviate, Function.update_self, ne_eq, hij, hij.symm,
    not_false_eq_true, Function.update_of_ne]
  abel

-- Two paths with the same endpoints give the same total payoff change.
example {Φ : G.Profile → U} (hΦ : G.IsExactPotential Φ) (p q : ℕ → G.Profile)
    (d e : ℕ → N) {m n : ℕ}
    (hp : ∀ k < m, p (k + 1) = StrategicGame.deviate (p k) (d k) (p (k + 1) (d k)))
    (hq : ∀ k < n, q (k + 1) = StrategicGame.deviate (q k) (e k) (q (k + 1) (e k)))
    (h0 : p 0 = q 0) (h1 : p m = q n) :
    ∑ k ∈ Finset.range m, (G.payoff (p (k + 1)) (d k) - G.payoff (p k) (d k)) =
      ∑ k ∈ Finset.range n, (G.payoff (q (k + 1)) (e k) - G.payoff (q k) (e k)) := by
  rw [hΦ.sum_payoff_sub p d hp, hΦ.sum_payoff_sub q e hq, h0, h1]

/-- Player `false` is paid for equal actions and player `true` for different actions. -/
def pursuit : StrategicGame Bool ℤ where
  strategy _ := Bool
  payoff σ i := if (σ false ^^ σ true) = i then 1 else 0

-- Every mover loses along this closed path of four moves, so no exact potential exists.
example : ¬ pursuit.IsExactPotentialGame := by
  rw [StrategicGame.isExactPotentialGame_iff_closed_path]
  intro h
  let p : ℕ → Bool → Bool := fun k i => if i then k % 4 = 2 ∨ k % 4 = 3 else k % 4 = 1 ∨ k % 4 = 2
  have hpath : ∀ k < 4, p (k + 1) =
      StrategicGame.deviate (G := pursuit) (p k) (k % 2 = 1) (p (k + 1) (k % 2 = 1)) := by
    intro k hk
    funext i
    match k, hk with
    | 0, _ | 1, _ | 2, _ | 3, _ => cases i <;> rfl
  have hclosed : p 4 = p 0 := by
    funext i
    cases i <;> rfl
  exact absurd (h p (fun k => k % 2 = 1) 4 hpath hclosed) (by decide)

end ExactPotential

section WeightedPotential

variable {N : Type*} [DecidableEq N] {G : StrategicGame N ℝ} {w : N → ℝ} {Φ : G.Profile → ℝ}

example [Finite G.Profile] [Nonempty G.Profile] (h : G.IsWeightedPotential w Φ)
    (hw : ∀ i, 0 < w i) : ∃ σ, G.IsNashEquilibrium σ :=
  (h.isOrdinalPotential hw).isGeneralizedOrdinalPotential.exists_isNashEquilibrium

end WeightedPotential

section OrdinalPotential

variable {N U : Type*} [DecidableEq N] [LinearOrder U] {G : StrategicGame N U}

-- With finitely many profiles, a real-valued potential can be replaced by a counting one.
example [Finite G.Profile] (h : G.IsOrdinalPotentialGame ℝ) : G.IsOrdinalPotentialGame ℕ := by
  obtain ⟨Φ, hΦ⟩ := h
  exact ⟨_, hΦ.hasNoWeakImprovementCycle.isOrdinalPotential_ncard⟩

-- With countably many profiles, rational and real potentials exist for the same games.
example [Countable G.Profile] : G.IsOrdinalPotentialGame ℚ ↔ G.IsOrdinalPotentialGame ℝ := by
  rw [StrategicGame.isOrdinalPotentialGame_iff_of_countable,
    StrategicGame.isOrdinalPotentialGame_iff_of_countable]

end OrdinalPotential

section BestResponsePotential

variable {N U V : Type*} [DecidableEq N] [LinearOrder U] [LinearOrder V]
  {G : StrategicGame N U} {Φ : G.Profile → V} [Finite G.Profile]

example [Nonempty G.Profile] (h : G.IsGeneralizedOrdinalPotential Φ) :
    ∃ σ, ¬ ∃ τ, G.Improves σ τ := by
  simpa only [StrategicGame.isNashEquilibrium_iff_no_improvement] using
    h.isPseudoPotential.exists_isNashEquilibrium

-- Best-response play in an ordinal potential game stops after finitely many moves.
example (h : G.IsOrdinalPotential Φ) (p : ℕ → G.Profile) :
    ∃ n, ¬ G.BestResponds (p n) (p (n + 1)) := by
  by_contra! hp
  exact h.isBestResponsePotential.no_infinite_best_response_path ⟨p, hp⟩

end BestResponsePotential

section Congestion

variable {N R C : Type*} [Fintype N] [DecidableEq N] [DecidableEq R] [AddCommGroup C]
    (G : CongestionGame N R C)

-- Potential gain is the player's saving, without assuming a finite resource type.
example (σ : ∀ i, G.strategy i) (i : N) (a : G.strategy i) :
    G.rosenthalPotential (Function.update σ i a) - G.rosenthalPotential σ =
      G.playerCost σ i - G.playerCost (Function.update σ i a) i :=
  (G.isExactPotential_rosenthalPotential σ i a).trans (neg_sub_neg _ _)

example [LinearOrder C] [AddRightStrictMono C]
    [Finite G.toStrategicGame.Profile] [Nonempty G.toStrategicGame.Profile] :
    ∃ σ, ¬ ∃ τ, G.toStrategicGame.Improves σ τ := by
  simpa only [StrategicGame.isNashEquilibrium_iff_no_improvement] using G.exists_isNashEquilibrium

end Congestion

section PriceOfAnarchy

variable {N K : Type*} [Fintype N] [DecidableEq N] [Field K] [LinearOrder K]
    [IsStrictOrderedRing K]

example {G : StrategicGame N K} {lam mu : K} (h : G.IsSmooth G.socialCost lam mu) (hmu : mu < 1)
    {σ : G.Profile} (hσ : G.IsNashEquilibrium σ) (τ : G.Profile) :
    G.socialCost σ ≤ lam / (1 - mu) * G.socialCost τ :=
  (h τ).le_of_isNashEquilibrium hmu le_rfl hσ

-- The same ratio bounds the expected cost of a coarse correlated equilibrium.
example {G : StrategicGame N ℝ} {lam mu : ℝ} (h : G.IsSmooth G.socialCost lam mu) (hmu : mu < 1)
    {ν : Convexity.StdSimplex ℝ G.Profile} (hν : G.IsApproxCCE ν 0) (τ : G.Profile) :
    ν.iConvexComb G.socialCost ≤ lam / (1 - mu) * G.socialCost τ := by
  rw [div_mul_eq_mul_div, le_div_iff₀' (sub_pos.mpr hmu)]
  simpa using (h τ).mul_iConvexComb_le_of_isApproxCCE (fun _ => le_rfl) hν

end PriceOfAnarchy

section Stackelberg

variable {A B : Type u} {U : Type v} {G : TwoPlayerGame A B U}
  {rule : TieBreaking} {a x : A} {b y : B}

-- Ties remaining after the rule cannot affect the payoff comparison.
example [LE U] (h : G.IsStackelbergResponse rule a b) (h' : G.IsStackelbergResponse rule a y) :
    G.payoff₁ a b ≤ G.payoff₁ a y :=
  h.payoff_le h'

example [Preorder U] (h : G.IsStackelbergEquilibrium rule a b)
    (hy : G.IsFollowerBestResponse x y) (hu : ∃! z, G.IsFollowerBestResponse x z) :
    G.payoff₁ x y ≤ G.payoff₁ a b :=
  h.payoff_le (hy.isStackelbergResponse hu rule)

example [Preorder U] (h : G.IsStackelbergEquilibrium rule a b)
    (hn : G.toStrategicGame.IsNashEquilibrium (G.profile x y))
    (hu : ∃! z, G.IsFollowerBestResponse x z) : G.payoff₁ x y ≤ G.payoff₁ a b :=
  h.nash_payoff_le hn hu

example [Preorder U] (h : G.IsStackelbergEquilibrium .optimistic a b)
    (h' : G.IsStackelbergEquilibrium .pessimistic x y) : G.payoff₁ x y ≤ G.payoff₁ a b :=
  h.payoff_le_of_optimistic h'.1.1

example [PartialOrder U] (h : G.IsStackelbergEquilibrium rule a b)
    (h' : G.IsStackelbergEquilibrium rule x y) : G.payoff₁ a b = G.payoff₁ x y :=
  h.payoff_eq h'

variable [LinearOrder U] [Finite B] [Nonempty B]

-- A pessimistic response realizes a guarantee against every best reply to this row.
example (G : TwoPlayerGame A B U) (a : A) :
    ∃ b, G.IsFollowerBestResponse a b ∧ ∀ y, G.IsFollowerBestResponse a y →
      G.payoff₁ a b ≤ G.payoff₁ a y :=
  G.exists_isStackelbergResponse .pessimistic a

variable [Finite A] [Nonempty A]

example (G : TwoPlayerGame A B U) (rule : TieBreaking) :
    ∃ a b, G.IsFollowerBestResponse a b ∧ G.payoff₁ a b = G.stackelbergValue rule := by
  obtain ⟨a, b, h⟩ := G.exists_isStackelbergEquilibrium rule
  exact ⟨a, b, h.1.1, h.payoff_eq_stackelbergValue⟩

-- The usual global uniqueness hypothesis supplies the comparison at every Nash row.
example (rule : TieBreaking) (hu : ∀ a, ∃! b, G.IsFollowerBestResponse a b)
    (hn : G.toStrategicGame.IsNashEquilibrium (G.profile a b)) :
    G.payoff₁ a b ≤ G.stackelbergValue rule :=
  TwoPlayerGame.nash_payoff_le_stackelbergValue rule hn (hu a)

example (hu : ∀ a, ∃! b, G.IsFollowerBestResponse a b)
    (hn : G.toStrategicGame.IsNashEquilibrium (G.profile a b)) :
    G.payoff₁ a b ≤ G.stackelbergValue .pessimistic := by
  rw [TwoPlayerGame.pessimisticValue_eq_optimisticValue hu]
  exact TwoPlayerGame.nash_payoff_le_optimisticValue hn

-- With unique replies, any attainable target is also guaranteed.
example (hu : ∀ a, ∃! b, G.IsFollowerBestResponse a b) {v : U}
    (hv : ∃ a b, G.IsFollowerBestResponse a b ∧ v ≤ G.payoff₁ a b) :
    ∃ a, ∀ b, G.IsFollowerBestResponse a b → v ≤ G.payoff₁ a b := by
  rw [← G.le_pessimisticValue_iff, TwoPlayerGame.pessimisticValue_eq_optimisticValue hu]
  exact G.le_optimisticValue_iff.mpr hv

example (h : G.IsStackelbergEquilibrium .pessimistic a b) :
    G.payoff₁ a b ≤ G.stackelbergValue .optimistic :=
  h.payoff_eq_stackelbergValue.le.trans G.pessimisticValue_le_optimisticValue

end Stackelberg

section ContinuousGames

open scoped NNReal RealInnerProductSpace

variable {N : Type*} [DecidableEq N] {E : N → Type*} (G : ConstrainedGame N E ℝ)

-- The constrained game uses the same deviations as the original strategic API.
example {σ : G.toStrategicGame.Profile} (hn : G.toStrategicGame.IsNashEquilibrium σ)
    (i : N) (a : E i) (ha : a ∈ G.actions i) :
    G.ownPayoff (G.profileEquiv σ).val i a ≤ G.ownPayoff (G.profileEquiv σ).val i (σ i).val :=
  isMaxOn_iff.mp ((G.isNashEquilibrium_iff_isMaxOn σ).mp hn i) a ha

variable [Fintype N] [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
  [∀ i, CompleteSpace (E i)] {r : N → ℝ}

variable (hr : ∀ i, 0 < r i)
  (hconc : ∀ x ∈ G.feasible, ∀ i, ConcaveOn ℝ (G.actions i) (G.ownPayoff x i))
  (hd : ∀ x ∈ G.feasible, ∀ i, DifferentiableAt ℝ (G.ownPayoff x i) (x i))

include hr hconc hd

example {σ : G.toStrategicGame.Profile} (hn : G.toStrategicGame.IsNashEquilibrium σ)
    (y : PiLp 2 E) (hy : y ∈ G.feasible) :
    0 ≤ ⟪G.weightedGradient r (G.profileEquiv σ), y - (G.profileEquiv σ).val⟫ :=
  (G.isNashEquilibrium_iff_solvesVI hr σ (hconc _ (G.profileEquiv σ).property)
    (hd _ (G.profileEquiv σ).property)).mp hn y hy

example (hs : StrictlyMonotoneOn G.feasible (G.weightedGradient r))
    {σ τ : G.toStrategicGame.Profile} (hσ : G.toStrategicGame.IsNashEquilibrium σ)
    (hτ : G.toStrategicGame.IsNashEquilibrium τ) (i : N) : σ i = τ i :=
  congrFun (G.isNashEquilibrium_eq_of_strictlyMonotone hr hconc hd hs hσ hτ) i

example {m : ℝ} {L : ℝ≥0} (hm : 0 < m)
    (hne : ∀ i, (G.actions i).Nonempty) (hc : ∀ i, IsClosed (G.actions i))
    (hmono : StronglyMonotoneOn G.feasible (G.weightedGradient r) m)
    (hlip : LipschitzWith L (G.weightedGradient r)) :
    ∃! σ, ¬ ∃ τ, G.toStrategicGame.Improves σ τ := by
  simpa only [StrategicGame.isNashEquilibrium_iff_no_improvement] using
    G.existsUnique_isNashEquilibrium hr hconc hd hne hc hmono hlip.lipschitzOnWith hm

end ContinuousGames

section ConcavePotential

variable {N : Type*} [Finite N] [DecidableEq N] {E : N → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
  {G : ConstrainedGame N E ℝ} {P : PiLp 2 E → ℝ}

-- Two equilibria of a concave potential game have the same potential.
example (hP : G.toStrategicGame.IsExactPotential fun σ => P (G.profileEquiv σ))
    (hconc : ConcaveOn ℝ G.feasible P) (hd : DifferentiableOn ℝ P G.feasible)
    {σ τ : G.toStrategicGame.Profile} (hσ : G.toStrategicGame.IsNashEquilibrium σ)
    (hτ : G.toStrategicGame.IsNashEquilibrium τ) :
    P (G.profileEquiv σ) = P (G.profileEquiv τ) := by
  have h (υ : G.toStrategicGame.Profile) :=
    ConstrainedGame.isNashEquilibrium_iff_isMaxOn_potential hP.isOrdinalPotential hconc υ
      (hd _ (G.profileEquiv υ).property)
  exact le_antisymm ((h τ).mp hτ (G.profileEquiv σ).property)
    ((h σ).mp hσ (G.profileEquiv τ).property)

example (hP : G.toStrategicGame.IsOrdinalPotential fun σ => P (G.profileEquiv σ))
    (hconc : StrictConcaveOn ℝ G.feasible P) (hd : DifferentiableOn ℝ P G.feasible)
    (hne : ∀ i, (G.actions i).Nonempty) (hc : ∀ i, IsCompact (G.actions i)) :
    ∃! σ, ¬ ∃ τ, G.toStrategicGame.Improves σ τ := by
  simpa only [StrategicGame.isNashEquilibrium_iff_no_improvement] using
    ConstrainedGame.existsUnique_isNashEquilibrium_of_strictConcaveOn_potential hP hconc hd hne hc

end ConcavePotential

section ConcaveCorrelated

variable {N : Type*} {E : N → Type*} [DecidableEq N] [Finite N] [∀ i, NormedAddCommGroup (E i)]
  [∀ i, NormedSpace ℝ (E i)] {G : ConstrainedGame N E ℝ} {P : PiLp 2 E → ℝ}

-- With a strictly concave potential and compact sets, there is exactly one correlated equilibrium.
example (hP : G.toStrategicGame.IsExactPotential fun σ => P (G.profileEquiv σ))
    (hconc : StrictConcaveOn ℝ G.feasible P) (hd : DifferentiableOn ℝ P G.feasible)
    (hne : ∀ i, (G.actions i).Nonempty) (hc : ∀ i, IsCompact (G.actions i)) :
    ∃! μ, G.toStrategicGame.IsCorrelatedEquilibrium μ := by
  obtain ⟨τ, hτ, -⟩ := ConstrainedGame.existsUnique_isNashEquilibrium_of_strictConcaveOn_potential
    hP.isOrdinalPotential hconc hd hne hc
  have h := ConstrainedGame.isCorrelatedEquilibrium_iff_of_strictConcaveOn_potential hP hconc hd hτ
  exact ⟨_, (h _).2 rfl, fun μ hμ => (h μ).1 hμ⟩

end ConcaveCorrelated

section CrossDerivative

-- A common payoff is its own potential, so the test recovers the symmetry of second
-- derivatives.
example {N : Type*} [Fintype N] [DecidableEq N] {f : (N → ℝ) → ℝ} (hf : ContDiff ℝ 2 f)
    (x : N → ℝ) (i j : N) :
    fderiv ℝ (fderiv ℝ f) x (Pi.single j 1) (Pi.single i 1) =
      fderiv ℝ (fderiv ℝ f) x (Pi.single i 1) (Pi.single j 1) := by
  let G : ConstrainedGame N (fun _ => ℝ) ℝ := ⟨fun _ => Set.univ, fun x _ => f x⟩
  have h : G.toStrategicGame.IsExactPotentialGame :=
    ⟨fun σ => f fun i => (σ i).val, fun _ _ _ => rfl⟩
  exact (ConstrainedGame.isExactPotentialGame_iff_cross_derivatives (fun _ => convex_univ)
    (fun _ => isOpen_univ) fun _ => hf.contDiffOn).mp h x (fun _ _ => trivial) i j 1 1

end CrossDerivative

section ApproximateImprovement

variable {N : Type*} [Finite N] [DecidableEq N] {G : StrategicGame N ℝ} {Φ : G.Profile → ℝ}

-- Bounded payoffs give approximate equilibria, without compact action sets.
example [Nonempty G.Profile] (h : G.IsExactPotential Φ) {C ε : ℝ}
    (hC : ∀ σ i, |G.payoff σ i| ≤ C) (hε : 0 < ε) : ∃ σ, G.IsApproxNashEquilibrium ε σ := by
  refine h.exists_isApproxNashEquilibrium (h.bddAbove_range (C := 2 * C) fun σ i a => ?_) hε
  have h₁ := (abs_le.mp (hC (StrategicGame.deviate σ i a) i)).2
  have h₂ := (abs_le.mp (hC σ i)).1
  linarith

end ApproximateImprovement

section MixedExtension

open Convexity

variable {N : Type*} [Fintype N] [DecidableEq N] (G : StrategicGame N ℝ)

example (a : G.Profile) (i : N) :
    G.mixedExtension.payoff (fun j => .single (a j)) i = G.payoff a i :=
  G.expectedPayoff_single a i

example (μ : ∀ j, MixedStrategy (G.strategy j)) (i : N) (p : MixedStrategy (G.strategy i)) :
    G.mixedExtension.IsBestResponse μ i p ↔
      ∀ a ∈ p.weights.support, ∀ b : G.strategy i,
        G.expectedPayoff (Function.update μ i (.single b)) i ≤
          G.expectedPayoff (Function.update μ i (.single a)) i :=
  G.isBestResponse_mixedExtension_iff μ i p

example (μ : ∀ j, MixedStrategy (G.strategy j)) :
    G.mixedExtension.IsNashEquilibrium μ ↔
      ∀ i, ∀ a ∈ (μ i).weights.support, ∀ b : G.strategy i,
        G.expectedPayoff (Function.update μ i (.single b)) i ≤
          G.expectedPayoff (Function.update μ i (.single a)) i :=
  G.isNashEquilibrium_mixedExtension_iff μ

example (μ : G.mixedExtension.Profile) (i : N) (a : G.strategy i) :
    ((independentProduct μ).iConvexComb fun s => G.payoff (StrategicGame.deviate s i a) i) =
      G.expectedPayoff (StrategicGame.deviate μ i (.single a)) i :=
  G.iConvexComb_independentProduct_deviate μ i a

-- In a two-player game, expected payoffs average over the columns and then over the rows.
example (u v : ℕ → ℕ → ℝ) (p q : MixedStrategy ℕ) :
    (TwoPlayerGame.mk u v).toStrategicGame.expectedPayoff (fun | .row => p | .col => q) .col =
      p.iConvexComb fun a => q.iConvexComb fun b => v a b :=
  TwoPlayerGame.expectedPayoff_eq_iConvexComb _ _ _

end MixedExtension

section Pareto

variable {N U : Type*} (G : StrategicGame N U)

example [Preorder U] [Finite G.Profile] [Nonempty G.Profile] :
    ∃ p, ∀ q, ¬ G.ParetoDominates q p :=
  G.exists_isParetoOptimal

example [Fintype N] [AddCommMonoid U] [PartialOrder U] [IsOrderedCancelAddMonoid U]
    {p : G.Profile} (h : ∀ q, ∑ i, G.payoff q i ≤ ∑ i, G.payoff p i) :
    G.IsParetoOptimal p :=
  G.isParetoOptimal_of_max_sum h

end Pareto

section Correlated

open Convexity

variable {N : Type*} [DecidableEq N] (G : StrategicGame N ℝ)

-- A pure Nash equilibrium placed as a point mass is a zero-tolerance CCE.
example {σ : G.Profile} (h : G.IsNashEquilibrium σ) :
    G.IsApproxCCE (.single σ) 0 := by
  intro i a
  simpa only [iConvexComb_single, add_zero] using h i a

-- A recommendation can be used without decidable equality or finite action spaces.
example {σ : G.Profile} (h : G.IsNashEquilibrium σ) :
    G.IsCorrelatedEquilibrium (.single σ) := by
  intro i f
  simpa only [iConvexComb_single, add_zero] using h i (f (σ i))

example {μ : StdSimplex ℝ G.Profile} {ε : ℝ} (h : G.IsApproxCE μ ε) :
    G.IsApproxCCE μ ε := h.isApproxCCE

example {μ : StdSimplex ℝ G.Profile} (h : G.IsCorrelatedEquilibrium μ)
    (i : N) (a b : G.strategy i) :
    0 ≤ μ.iConvexComb ({s : G.Profile | s i = a}.indicator fun s =>
      G.payoff s i - G.payoff (StrategicGame.deviate s i b) i) :=
  (G.isCorrelatedEquilibrium_iff μ).mp h i a b

example [Fintype N] (p : G.mixedExtension.Profile) (ε : ℝ) :
    G.IsApproxCE (independentProduct p) ε ↔ G.IsApproxCCE (independentProduct p) ε :=
  (G.isApproxCE_independentProduct_iff p ε).trans (G.isApproxCCE_independentProduct_iff p ε).symm

example [Fintype N] {p : G.mixedExtension.Profile}
    (hp : G.mixedExtension.IsNashEquilibrium p) {i : N} {a : G.strategy i}
    (ha : 0 < (p i).weights a) :
    G.expectedPayoff p i = G.expectedPayoff (StrategicGame.deviate p i (.single a)) i :=
  StrategicGame.IsNashEquilibrium.expectedPayoff_eq_of_pos hp ha

example {μ : StdSimplex ℝ G.Profile} {ε δ : ℝ} {v : G.Profile → N → ℝ}
    (h : G.IsApproxCE μ ε) (hd : ∀ s i, |v s i - G.payoff s i| ≤ δ) :
    (StrategicGame.mk G.strategy v).IsApproxCE μ (ε + 2 * δ) :=
  h.perturb hd

example {μ : StdSimplex ℝ G.Profile} {ε δ : ℝ} {v : G.Profile → N → ℝ}
    (h : G.IsApproxCCE μ ε) (hd : ∀ s i, |v s i - G.payoff s i| ≤ δ) :
    (StrategicGame.mk G.strategy v).IsApproxCCE μ (ε + 2 * δ) :=
  h.perturb hd

-- Larger tolerances relax the coarse correlated equilibrium inequalities.
example {μ : StdSimplex ℝ G.Profile} {ε δ : ℝ} (h : G.IsApproxCCE μ ε) (hεδ : ε ≤ δ) :
    G.IsApproxCCE μ δ :=
  fun i a => (h i a).trans (add_le_add le_rfl hεδ)

-- A mixed Nash equilibrium is a coarse correlated equilibrium.
example [Fintype N] {p : G.mixedExtension.Profile} (hp : G.mixedExtension.IsNashEquilibrium p) :
    G.IsApproxCCE (independentProduct p) 0 :=
  (G.isApproxCCE_independentProduct_iff p 0).mpr
    (StrategicGame.isApproxNashEquilibrium_zero_iff.mpr hp)

end Correlated

section PotentialConstructions

open StrategicGame

variable {N U : Type*} [DecidableEq N] [AddCommGroup U]

-- A common payoff is its own exact potential.
example {S : N → Type*} (F : (∀ i, S i) → U) :
    (StrategicGame.mk S fun σ _ => F σ).IsExactPotential F :=
  isExactPotential_iff_exists_dummy.mpr
    ⟨fun _ _ => 0, fun _ _ _ => rfl, fun _ _ => (add_zero _).symm⟩

-- Imposing action constraints keeps the potential.
example {E : N → Type*} (G : ConstrainedGame N E U) {P : (∀ i, E i) → U}
    (hP : (StrategicGame.mk E G.payoff).IsExactPotential P) :
    G.toStrategicGame.IsExactPotential fun σ => P fun i => (σ i).val :=
  hP.comap fun _ => Subtype.val

-- Real linear combinations of exact potential games.
example {S : N → Type*} {u v : (∀ i, S i) → N → ℝ} {Φ Ψ : (∀ i, S i) → ℝ} (a b : ℝ)
    (hu : (StrategicGame.mk S u).IsExactPotential Φ)
    (hv : (StrategicGame.mk S v).IsExactPotential Ψ) :
    (StrategicGame.mk S (a • u + b • v)).IsExactPotential (a • Φ + b • Ψ) :=
  (hu.smul a).add (hv.smul b)

-- Three players on a line of integers, with pairwise products as interactions.
example : (StrategicGame.mk (fun _ : Fin 3 => ℤ) fun σ i =>
    ∑ j ∈ Finset.univ.erase i, σ i * σ j + σ i ^ 2).IsExactPotential fun σ =>
      ∑ i, ∑ j with j < i, σ i * σ j + ∑ i, σ i ^ 2 :=
  isExactPotential_of_symmetric_interactions (G := .mk (fun _ => ℤ) _)
    (fun _ _ (x y : ℤ) => x * y) (fun _ (x : ℤ) => x ^ 2)
    (fun _ _ _ (x y : ℤ) => mul_comm x y) fun _ _ => rfl

end PotentialConstructions

section Existence

open Set

variable {N : Type*} [Fintype N] [DecidableEq N]

-- Every finite game has a correlated equilibrium, because it has a mixed Nash equilibrium.
example (G : StrategicGame N ℝ) [∀ i, Finite (G.strategy i)] [∀ i, Nonempty (G.strategy i)] :
    ∃ μ, G.IsCorrelatedEquilibrium μ := by
  obtain ⟨p, hp⟩ := G.exists_isNashEquilibrium_mixedExtension
  exact ⟨_, (G.isCorrelatedEquilibrium_independentProduct_iff p).mpr hp⟩

-- The payoffs of a concave game do not have to be differentiable.
example : ∃ σ, (⟨fun _ => Icc 0 1, fun x i => -|x i - x (!i)|⟩ :
    ConstrainedGame Bool (fun _ => ℝ) ℝ).toStrategicGame.IsNashEquilibrium σ := by
  refine ConstrainedGame.exists_isNashEquilibrium_of_concaveOn (fun _ => ⟨0, by simp⟩)
    (fun _ => isCompact_Icc) (fun i => Continuous.continuousOn (by fun_prop)) fun x _ i => ?_
  have h : ConcaveOn ℝ (Icc 0 1) fun a : ℝ => -|a - x (!i)| :=
    ((convexOn_dist (x (!i)) (convex_Icc 0 1)).neg).congr fun a _ => by simp [Real.dist_eq]
  exact h.congr fun a _ => by simp [ConstrainedGame.ownPayoff]

-- One player wants to be close to the other player on an interval, who wants to be far away.
example : ∃ μ, (⟨fun _ => Icc (0 : ℝ) 1, fun x i => if i then dist (x i) (x (!i))
    else -dist (x i) (x (!i))⟩ : StrategicGame Bool ℝ).measureExtension.IsNashEquilibrium μ := by
  refine StrategicGame.exists_isNashEquilibrium_measureExtension fun i => ?_
  cases i <;> simp <;> fun_prop

-- In an equilibrium in probability measures, no player gains from a pure action.
example {N : Type*} [Fintype N] [DecidableEq N] {G : StrategicGame N ℝ}
    [∀ i, MeasurableSpace (G.strategy i)] {μ : G.measureExtension.Profile}
    (hm : ∀ i, Measurable fun a => G.payoff a i) (hb : ∀ i, ∃ C, ∀ a, |G.payoff a i| ≤ C)
    (h : G.measureExtension.IsNashEquilibrium μ) (i : N) (a : G.strategy i) :
    ∫ b, G.payoff (StrategicGame.deviate b i a) i
      ∂(MeasureTheory.ProbabilityMeasure.pi μ : MeasureTheory.Measure (∀ i, G.strategy i)) ≤
        G.measureExtension.payoff μ i :=
  (StrategicGame.isNashEquilibrium_measureExtension_iff hm hb).mp h i a

-- The payoff of a deviation is an average over pure actions.
example {N : Type*} [Fintype N] [DecidableEq N] {G : StrategicGame N ℝ}
    [∀ i, MeasurableSpace (G.strategy i)] {μ : G.measureExtension.Profile} {i : N}
    {ν : MeasureTheory.ProbabilityMeasure (G.strategy i)} {c : ℝ} (hc : ∀ a, G.payoff a i = c) :
    G.measureExtension.payoff (StrategicGame.deviate μ i ν) i = c := by
  rw [StrategicGame.measureExtension_payoff_deviate] <;> simp [hc]

end Existence

section MonotoneVI

-- A game with constant payoffs has a constant zero field.
example (a b : ℝ) (h : a ≤ b) (c : ℝ) :
    let G : ConstrainedGame Bool (fun _ => ℝ) ℝ := ⟨fun _ => Set.Icc a b, fun _ _ => c⟩
    ∃ σ, G.toStrategicGame.IsNashEquilibrium σ := by
  intro G
  have hG : G.weightedGradient (fun _ => 1) = 0 := by
    funext x
    ext i
    change (-1 : ℝ) • gradient (fun _ : ℝ => c) (x i) = 0
    rw [gradient_fun_const, smul_zero]
  refine G.exists_isNashEquilibrium_of_monotone (r := fun _ => 1) (fun _ => one_pos)
    (fun _ _ _ => concaveOn_const _ (convex_Icc a b)) (fun _ _ _ => differentiableAt_const _)
    (fun _ => Set.nonempty_Icc.mpr h) (fun _ => isCompact_Icc) ?_ ?_
  · rw [hG]
    exact continuousOn_const
  · rw [hG, stronglyMonotoneOn_zero_iff]
    simp

end MonotoneVI

section VariationalStability

variable {N : Type*} [Fintype N] [DecidableEq N] {V : N → Type*} [∀ i, NormedAddCommGroup (V i)]
  [∀ i, InnerProductSpace ℝ (V i)] [∀ i, CompleteSpace (V i)] {G : ConstrainedGame N V ℝ}

-- A stable set gives a pure equilibrium, although payoffs need not be concave.
example {r : N → ℝ} {S : Set (PiLp 2 V)} (hr : ∀ i, 0 < r i) (hv : ∀ i, Convex ℝ (G.actions i))
    (hd : ∀ x ∈ G.feasible, ∀ i, DifferentiableAt ℝ (G.ownPayoff x i) (x i))
    (hS : IsVariationallyStable G.feasible (G.weightedGradient r) S) :
    ∃ σ, G.toStrategicGame.IsNashEquilibrium σ := by
  obtain ⟨p, hp⟩ := hS.nonempty
  exact ⟨G.profileEquiv.symm ⟨p, hS.subset hp⟩,
    (ConstrainedGame.isNashEquilibrium_iff_mem_of_isVariationallyStable hr hv hd hS _).mpr hp⟩

end VariationalStability

section StandardBestResponse

open Filter MathlibExtras Topology
open scoped NNReal

variable {N U : Type*} [Finite N] [DecidableEq N] [LE U] {g : (N → ℝ≥0) → N → ℝ≥0}
  {u : (N → ℝ≥0) → N → U}

-- Best-response play from two starts ends at the same profile.
example (hg : IsStandard g)
    (hbr : ∀ σ i a, StrategicGame.IsBestResponse
      (⟨fun _ => ℝ≥0, u⟩ : StrategicGame N U) σ i a ↔ a = g σ i)
    {τ : N → ℝ≥0} (hτ : g τ ≤ τ) :
    ∃ σ, ∀ υ : N → ℝ≥0, Tendsto (fun n => g^[n] υ) atTop (𝓝 σ) := by
  obtain ⟨σ, hσ⟩ := (StrategicGame.exists_isNashEquilibrium_iff_of_isStandard hg hbr).mpr ⟨τ, hτ⟩
  exact ⟨σ, StrategicGame.tendsto_iterate_of_isStandard hg hbr hσ⟩

end StandardBestResponse

section Supermodular

variable {N : Type*} [DecidableEq N] {G : StrategicGame N ℝ} [∀ i, CompleteLattice (G.strategy i)]
  [∀ i, TopologicalSpace (G.strategy i)] [∀ i, CompactSpace (G.strategy i)]

-- If the least and the greatest equilibrium agree, then the equilibrium is unique.
example [∀ i, OrderClosedTopology (G.strategy i)] (hG : G.IsSupermodular)
    (hc : ∀ (σ : G.Profile) (i : N),
      UpperSemicontinuous fun a : G.strategy i => G.payoff (StrategicGame.deviate σ i a) i)
    (h : ∀ σ τ, G.IsNashEquilibrium σ → G.IsNashEquilibrium τ → σ ≤ τ → σ = τ) :
    ∃! σ, G.IsNashEquilibrium σ := by
  obtain ⟨σ, τ, hσ, hτ, hb⟩ := hG.exists_isNashEquilibrium_bounds hc
  obtain rfl := h σ τ hσ hτ (hb σ hσ).2
  exact ⟨σ, hσ, fun υ hυ => le_antisymm (hb υ hυ).2 (hb υ hυ).1⟩

end Supermodular

section Refinements

variable {N : Type*} [Fintype N] [DecidableEq N] {G : StrategicGame N ℝ}
  [∀ i, Finite (G.strategy i)]

-- Every finite game has an equilibrium that only uses rationalizable strategies.
example [∀ i, Nonempty (G.strategy i)] : ∃ μ, G.mixedExtension.IsNashEquilibrium μ ∧
    ∀ i a, 0 < (μ i).weights a → a ∈ G.rationalizable i := by
  obtain ⟨μ, hμ⟩ := G.exists_isPerfectEquilibrium
  exact ⟨μ, hμ.isNashEquilibrium, fun i a => hμ.isNashEquilibrium.mem_rationalizable⟩

-- A pure strategy that is weakly dominated by a pure strategy is not used.
example {μ : G.mixedExtension.Profile} (h : G.IsPerfectEquilibrium μ) {i : N}
    {a b : G.strategy i}
    (hle : ∀ σ : G.Profile, G.payoff (StrategicGame.deviate σ i a) i ≤
      G.payoff (StrategicGame.deviate σ i b) i)
    (hlt : ∃ σ : G.Profile, G.payoff (StrategicGame.deviate σ i a) i <
      G.payoff (StrategicGame.deviate σ i b) i) : (μ i).weights a = 0 :=
  h.weights_eq_zero (.single b) (by simpa using hle) (by simpa using hlt)

-- If a strategy is never worse than the one in a perfect equilibrium, then it is never better.
example {μ : G.mixedExtension.Profile} (h : G.IsPerfectEquilibrium μ) {i : N}
    {p : MixedStrategy (G.strategy i)}
    (hle : ∀ σ : G.Profile,
      ((μ i).iConvexComb fun a => G.payoff (StrategicGame.deviate σ i a) i) ≤
        p.iConvexComb fun a => G.payoff (StrategicGame.deviate σ i a) i) (σ : G.Profile) :
    (p.iConvexComb fun a => G.payoff (StrategicGame.deviate σ i a) i) =
      (μ i).iConvexComb fun a => G.payoff (StrategicGame.deviate σ i a) i := by
  by_contra hne
  exact h.not_weaklyDominates i p (StrategicGame.weaklyDominates_mixedExtension_iff.2
    ⟨hle, σ, lt_of_le_of_ne (hle σ) (Ne.symm hne)⟩)

-- With two players, it is enough to check each strategy of a Nash equilibrium on its own.
example {A B : Type} [Finite A] [Finite B] {G : TwoPlayerGame A B ℝ}
    {μ ν : G.toStrategicGame.mixedExtension.Profile} (hμ : G.toStrategicGame.IsPerfectEquilibrium μ)
    (hν : G.toStrategicGame.IsPerfectEquilibrium ν)
    (h : G.toStrategicGame.mixedExtension.IsNashEquilibrium (StrategicGame.deviate μ .row (ν .row))) :
    G.toStrategicGame.IsPerfectEquilibrium (StrategicGame.deviate μ .row (ν .row)) := by
  refine TwoPlayerGame.isPerfectEquilibrium_iff.2 ⟨h, fun i p => ?_⟩
  have (j : TwoPlayer) : Finite (G.toStrategicGame.strategy j) := by
    cases j
    exacts [‹Finite A›, ‹Finite B›]
  cases i
  · simpa using hν.not_weaklyDominates .row p
  · simpa [StrategicGame.deviate] using hμ.not_weaklyDominates .col p

-- A proper equilibrium never uses an action that is strictly dominated by another one.
example {μ : G.mixedExtension.Profile} (h : G.IsProperEquilibrium μ)
    {i : N} {a b : G.strategy i} (hab : ∀ σ : G.Profile,
      G.payoff (G.deviate σ i a) i < G.payoff (G.deviate σ i b) i) (σ : G.Profile) :
    (μ i).weights a = 0 :=
  h.isPerfectEquilibrium.weights_eq_zero (.single b)
    (fun σ => by rw [Convexity.iConvexComb_single]; exact (hab σ).le)
    ⟨σ, by rw [Convexity.iConvexComb_single]; exact hab σ⟩

-- If there is only one equilibrium, then all refinements agree.
example [∀ i, Nonempty (G.strategy i)] {μ : G.mixedExtension.Profile}
    (h : ∀ ν, G.mixedExtension.IsNashEquilibrium ν → ν = μ) :
    G.IsStrictlyPerfectEquilibrium μ ∧ G.IsProperEquilibrium μ := by
  obtain ⟨ν, hν⟩ := G.exists_isProperEquilibrium
  exact ⟨StrategicGame.isStrictlyPerfectEquilibrium_of_forall_eq h, h ν hν.isNashEquilibrium ▸ hν⟩

end Refinements

section LogitEquilibria

open Convexity StrategicGame

-- In each finite game, there is a profile with all actions in use from which nobody gains much.
example {N : Type*} [Fintype N] [DecidableEq N] (G : StrategicGame N ℝ)
    [∀ i, Fintype (G.strategy i)] [∀ i, Nonempty (G.strategy i)] {ε : ℝ} (hε : 0 < ε) :
    ∃ μ : G.mixedExtension.Profile, (∀ i a, 0 < (μ i).weights a) ∧
      ∀ i p, G.expectedPayoff (deviate μ i p) i ≤
        G.expectedPayoff μ i + ε * Real.log (Fintype.card (G.strategy i)) := by
  obtain ⟨μ, hμ⟩ := exists_isLogitEquilibrium G fun _ => ε
  exact ⟨μ, hμ.weights_pos, fun i p => hμ.expectedPayoff_deviate_le hε p⟩

end LogitEquilibria

section EliminationOrders

variable {N U : Type*} [DecidableEq N] [Finite N] [LinearOrder U] {G : StrategicGame N U}
  [∀ i, Finite (G.strategy i)] [∀ i, Nonempty (G.strategy i)]

-- If one order leaves one profile, then the game is solved by dominance.
example {σ : G.Profile} (h : G.IsStrictEliminationResult fun i => {σ i}) :
    G.IsDominanceSolvable := by
  have hi (i : N) (a : G.strategy i) : a = σ i ↔ ∀ n, G.Survives n i a :=
    Set.ext_iff.1 (h.eq_survives i) a
  exact ⟨σ, fun i => (hi i _).1 rfl, fun τ hτ => funext fun i => (hi i _).2 (hτ i)⟩

-- If an order for weak dominance leaves one profile, then it is an equilibrium.
example {σ : G.Profile} (h : G.IsWeakEliminationResult fun i => {σ i}) :
    G.IsNashEquilibrium σ :=
  StrategicGame.isNashEquilibrium_of_eliminatesWeakly h.1 (fun _ => rfl) fun i a ha => by
    rw [Set.mem_singleton_iff.1 ha, StrategicGame.deviate_eq_self]

end EliminationOrders

section WeaklyAcyclic

open Filter MeasureTheory

variable {N : Type*} [DecidableEq N] {G : StrategicGame N ℝ} [Finite G.Profile]
  [∀ i, Finite (G.strategy i)]

-- In a finite ordinal potential game, random best replies end in a Nash equilibrium.
example [MeasurableSpace G.Profile] [MeasurableSingletonClass G.Profile] {Φ : G.Profile → ℝ}
    (h : G.IsOrdinalPotential Φ) {P : G.Profile → Convexity.StdSimplex ℝ G.Profile}
    (hP : IsRandomWalkAlong G.BestResponds P) (σ : G.Profile) :
    ∀ᵐ x ∂chainLaw P σ, ∃ τ, G.IsNashEquilibrium τ ∧ ∀ᶠ n in atTop, chainState σ n x = τ :=
  (StrategicGame.isWeaklyAcyclicUnderBestReplies_iff_ae_eventually hP).1
    h.isBestResponsePotential.isWeaklyAcyclicUnderBestReplies σ

-- Such random best replies exist in every finite game.
example : ∃ P : G.Profile → Convexity.StdSimplex ℝ G.Profile, IsRandomWalkAlong G.BestResponds P :=
  exists_isRandomWalkAlong _

end WeaklyAcyclic

section Experiments

open StrategicGame

-- In a finite game with an exact potential, rare experiments lead to an equilibrium in at least 99
-- percent of the steps.
example {N : Type*} [Fintype N] [DecidableEq N] {G : StrategicGame N ℝ}
    [∀ i, Fintype (G.strategy i)] [∀ i, Nonempty (G.strategy i)] {Φ : G.Profile → ℝ}
    (hΦ : G.IsExactPotential Φ) : ∃ ε > 0, ∃ T₀ : ℕ, ∀ T ≥ T₀, ∀ x, (1 - 1 / 100) * T ≤
      ∑ t ∈ Finset.range T,
        G.equilibriumChance (fun i => uniformExperiment (G.strategy i) ε) x t := by
  have h := hΦ.isOrdinalPotential.isGeneralizedOrdinalPotential.isWeaklyAcyclicUnderBestReplies
  obtain ⟨ε, hε, h⟩ := h.isWeaklyAcyclic.exists_forall_share_le (δ := 1 / 100) (by norm_num)
  exact ⟨ε, hε, h ε hε le_rfl⟩

end Experiments

section Implementation

variable {N A Θ : Type*} [Fintype N] [DecidableEq N] {v : Θ → N → A → ℝ} {F : Θ → Set A}

-- If the payoffs are the same in two states, then rules can only lead to the same outcomes.
example {M : Mechanism N A} (h : M.Implements v F) {θ θ' : Θ} (hv : v θ = v θ') : F θ = F θ' :=
  Set.Subset.antisymm (fun a ha => h.isMaskinMonotonic θ θ' a ha fun _ _ hb => hv ▸ hb)
    fun a ha => h.isMaskinMonotonic θ' θ a ha fun _ _ hb => hv ▸ hb

-- Under Maskin's rules, no equilibrium has an outcome that can be improved for everybody.
example [Nonempty N] (h3 : 3 ≤ Fintype.card N) (θ : Θ)
    {m : ((maskinMechanism v (weaklyEfficient v)).game (v θ)).Profile}
    (hm : ((maskinMechanism v (weaklyEfficient v)).game (v θ)).IsNashEquilibrium m) (b : A) :
    ∃ i, v θ i b ≤ v θ i ((maskinMechanism v (weaklyEfficient v)).outcome m) := by
  by_contra! hb
  exact (implements_weaklyEfficient v h3 θ _).2 ⟨m, hm, rfl⟩ ⟨b, hb⟩

end Implementation

section VirtualImplementation

open Convexity

-- If the preferences are known, then the favorite lottery of the own utility is the best choice.
example {A : Type*} [Fintype A] [Nonempty A] {n : ℕ} (u : Fin n → A → ℝ)
    (hu : ∀ i, ∃ a b, u i a ≠ u i b) (h : ∀ i j, i ≠ j → ¬SamePreferences (u i) (u j)) (i j : Fin n) :
    expectedUtility (u i) (favoriteLottery (u j)) ≤
      expectedUtility (u i) (favoriteLottery (u i)) := by
  rcases eq_or_ne i j with rfl | hij
  · exact le_rfl
  · exact (expectedUtility_favoriteLottery_lt (hu i) (h i j hij)).le

end VirtualImplementation

section HiddenActions

variable {A S : Type*} [Fintype S] {P : ContractProblem A S} {a : A} {pay : S → ℝ}

-- If both are neutral to risk, then a hidden action costs the principal nothing.
example (h : P.IsFirstBest a pay) {c : A → ℝ} (hU : ∀ a x, P.agentUtility a x = x - c a)
    (hW : ∀ x, P.principalUtility x = x) :
    ∃ pay', P.IsSecondBest a pay' ∧ P.principalPayoff a pay' = P.principalPayoff a pay := by
  have hW' : P.principalUtility = id := funext hW
  obtain ⟨h₁, -, h₂⟩ := h.isSecondBest_fee (H := fun a => -c a) (K := fun _ => 1)
    (fun _ => one_pos) (fun a x => by rw [hU]; ring)
    (by rw [hW']; exact concaveOn_id convex_univ) (by rw [hW']; exact strictMono_id) rfl
  exact ⟨_, h₁, h₂⟩

-- With two actions, the condition on the decreasing effect is always true.
example [LinearOrder S] [LocallyFiniteOrderBot S] {P : ContractProblem (Fin 2) S} (e : Fin 2 → ℝ) :
    P.HasDecreasingEffect e := by
  intro s a b c hab hbc
  omega

-- Two outputs with the same probability for each action pay the same.
example {H : A → ℝ} {V : ℝ → ℝ} (h : P.IsSecondBest a pay)
    (hU : ∀ a x, P.agentUtility a x = H a + V x) (hV : StrictConcaveOn ℝ Set.univ V)
    (hmono : StrictMono V) (hW : ∀ x, P.principalUtility x = x) {s t : S} (hs : 0 < P.law a s)
    (ht : 0 < P.law a t) (hst : ∀ b, P.law b s = P.law b t) : pay s = pay t := by
  have hW' (x : ℝ) : P.principalUtility x = 1 * x + 0 := by rw [hW]; ring
  exact le_antisymm (h.pay_le hU hV hmono one_pos hW' hs ht fun b => by rw [hst, hst])
    (h.pay_le hU hV hmono one_pos hW' ht hs fun b => by rw [hst, hst])

-- With only two outputs, the marginal effects of all efforts are multiples of each other.
example {N : Type*} {d : N → Bool → ℝ} (h : ∀ i, ∑ s, d i s = 0) :
    ¬ Partnership.HaveDifferentEffects d := by
  rintro ⟨i, j, s, t, hst⟩
  have hi := h i
  have hj := h j
  rw [Fintype.sum_bool] at hi hj
  refine hst ?_
  cases s <;> cases t
  · rfl
  · linear_combination d j true * hi - d i true * hj
  · linear_combination d i true * hj - d j true * hi
  · rfl

end HiddenActions

section SinglePeaked

variable {N A : Type*} [Fintype N] [LinearOrder A] {u : N → A → ℝ} {p : N → A}

-- With an odd number of voters, two parties cannot be different in an equilibrium.
example (hN : Odd (Fintype.card N)) (hu : ∀ i, IsSinglePeaked (u i) (p i)) {a b : A}
    (h : (partyGame u).IsSaddlePoint a b) : a = b := by
  rw [isSaddlePoint_partyGame_iff hu] at h
  exact h.1.eq_of_odd hN h.2

-- Some option never loses a direct vote.
example [Nonempty N] (hu : ∀ i, IsSinglePeaked (u i) (p i)) : ∃ a, IsWeakCondorcetWinner u a := by
  obtain ⟨m, hm⟩ := exists_isMedian p
  exact ⟨m, (isWeakCondorcetWinner_iff_isMedian hu).2 hm⟩

-- For an odd number of voters who are never indifferent, the majority puts all options in an order.
example (hN : Odd (Fintype.card N)) (hu : ∀ i, IsSinglePeaked (u i) (p i))
    (hi : ∀ i, Function.Injective (u i)) {a b c : A} (hac : a ≠ c)
    (h : ¬ MajorityPrefers u a c) (hab : MajorityPrefers u a b) : MajorityPrefers u c b :=
  ((majorityPrefers_or_majorityPrefers hN hi hac).resolve_left h).trans hu hab

end SinglePeaked

section ApprovalVoting

variable {A : Type*} [DecidableEq A] [Fintype A] {u : A → ℝ}

-- With approval voting, a voter with exactly one best candidate can name only this one.
example {R P : Finset A → Finset A → Prop} (h : IsOutcomePreference u R P) {a b : A}
    (hab : u b < u a) (ha : bestCandidates u = {a}) :
    IsAdmissibleBallot R P (approvalSystem A) {a} := by
  refine (isAdmissibleBallot_approvalSystem_iff h ⟨b, a, hab⟩).2 ⟨ha.subset, ?_⟩
  rw [Finset.disjoint_singleton_right, mem_worstCandidates]
  exact fun hw => (hw b).not_gt hab

-- The empty ballot is never admissible under plurality voting.
example (hu : ∃ a b, u a < u b) : ¬ IsAdmissibleBallot
    (fun X Y => averageValue u Y ≤ averageValue u X)
    (fun X Y => averageValue u Y < averageValue u X) {1} (∅ : Finset A) := fun h => by
  obtain ⟨a, -, ha⟩ :=
    (isAdmissibleBallot_plurality_iff (isOutcomePreference_averageValue u) hu).1 h
  exact Finset.singleton_ne_empty a ha.symm

end ApprovalVoting

section PhantomVoters

variable {N : Type*} [Fintype N] [DecidableEq N]

-- A rule that ignores all votes is also a median, with equal fixed votes.
example (a : Fin 5) : ∃ b : Fin (Fintype.card N + 1) → Fin 5, ∀ p : N → Fin 5,
    IsMedian (Sum.elim p b) a :=
  (isStrategyproof_and_isAnonymous_iff (f := fun _ => a) (e := fun k => ((k : ℕ) : ℝ))
    fun _ _ h => Nat.cast_lt.2 h).1 ⟨fun _ _ _ _ _ => le_rfl, fun _ _ => rfl⟩

end PhantomVoters

section EquilibriumManifold

open Convexity Filter StrategicGame Topology

variable {N : Type*} [Fintype N] [DecidableEq N] {A : N → Type*} [∀ i, Finite (A i)]

-- For fixed payoffs, a limit of equilibria is an equilibrium.
example {u : (∀ i, A i) → N → ℝ} {σ : ℕ → ∀ i, MixedStrategy (A i)} {σ' : ∀ i, MixedStrategy (A i)}
    (h : ∀ k, (ofPayoffFun u).mixedExtension.IsNashEquilibrium (σ k))
    (hσ : Tendsto σ atTop (𝓝 σ')) : (ofPayoffFun u).mixedExtension.IsNashEquilibrium σ' :=
  isNashEquilibrium_of_tendsto tendsto_const_nhds hσ (.of_forall h)

-- A continuous path of equilibria connects the equilibria of two games.
example [∀ i, Nonempty (A i)] (x y : equilibriumManifold A) : Joined x y :=
  have := contractibleSpace_equilibriumManifold (A := A)
  PathConnectedSpace.joined x y

end EquilibriumManifold

section VetoPower

variable {N A : Type*} [Fintype N] [Fintype A] [Nonempty A]

-- For some option `a`, no majority agrees that at least half of the options are better than `a`.
example (u : N → A → ℕ) : ∃ a, ∀ T : Finset N, Fintype.card N < 2 * T.card →
    2 * ({b | ∀ i ∈ T, u i a < u i b} : Finset A).card < Fintype.card A := by
  obtain ⟨a, ha⟩ := exists_minority_principle u
  refine ⟨a, fun T hT => ?_⟩
  have h := ha T
  have hp : 0 < Fintype.card A := Fintype.card_pos
  by_contra! hle
  have h1 := Nat.mul_lt_mul_of_pos_right hT hp
  have h2 := Nat.mul_le_mul_left (Fintype.card N) hle
  linarith

-- If one member decides alone, then the best options of this member are stable.
example (M : Mechanism N A) {u : N → A → ℕ} {x : ∀ i, M.message i}
    (h : M.IsStrongEquilibrium u x) {i : N} (hi : ∀ B : Set A, B.Nonempty → M.effectivity {i} B)
    (b : A) : u i b ≤ u i (M.outcome x) := by
  by_contra! hlt
  exact h.outcome_mem_effectivityCore {i} (hi _ ⟨b, fun j hj => by
    rwa [Set.mem_singleton_iff.1 hj]⟩)

end VetoPower

section LocationGame

-- With quadratic costs, the prices for the two ends are a Nash equilibrium of the game.
example : (priceGame (marketShare (fun d => 2 * d ^ 2) 0 1)).toStrategicGame.IsNashEquilibrium
    ((priceGame _).profile ⟨2, by simp⟩ ⟨2, by simp⟩) := by
  rw [isNashEquilibrium_priceGame_iff, isPriceEquilibrium_quadratic_iff] <;> norm_num

-- With linear costs, two sellers in the middle of the two halves can still have stable prices.
example {t : ℝ} (ht : 0 < t) :
    ∃ p q, IsPriceEquilibrium (marketShare (fun d => t * d) (1 / 4) (1 - 1 / 4)) p q :=
  (exists_isPriceEquilibrium_symmetric_iff ht (by norm_num) (by norm_num)).2 le_rfl

end LocationGame

section Replicator

open Convexity StrategicGame

variable {N : Type*} [Fintype N] [DecidableEq N] {G : StrategicGame N ℝ}

-- If a player only uses one action, then the replicator dynamics do not change this strategy.
example (x : G.mixedExtension.Profile) (i : N) (c : G.strategy i)
    (h : x i = StdSimplex.single c) : G.replicator x i c = 0 := by
  have h₁ : deviate (G := G.mixedExtension) x i (StdSimplex.single c) = x := by
    rw [deviate, ← h, Function.update_eq_self]
  rw [replicator, h₁, sub_self, mul_zero]

-- An action that is always worse than another one disappears.
example [∀ i, Finite (G.strategy i)] {y : ℝ → G.mixedExtension.Profile} (hy : G.IsReplicatorPath y)
    (h₀ : ∀ i c, 0 < (y 0 i).weights c) {i : N} {b c : G.strategy i}
    (h : ∀ a, G.payoff (deviate a i b) i < G.payoff (deviate a i c) i) :
    Filter.Tendsto (fun t => (y t i).weights b) Filter.atTop (nhds 0) :=
  hy.tendsto_weights_zero (h₀ i c) h

-- With two actions for each player and equal probabilities at the start, no fixed action would have
-- been better on average by more than `log 2 / T` until the time `T`.
example {G : StrategicGame (Fin 3) ℝ} [∀ i, Finite (G.strategy i)]
    {y : ℝ → G.mixedExtension.Profile} (hy : G.IsReplicatorPath y)
    (h₀ : ∀ i c, (y 0 i).weights c = 1 / 2) {T : ℝ} (hT : 0 < T) :
    G.IsApproxCCE (G.averagePlay y T) (Real.log 2 / T) := by
  simpa using hy.isApproxCCE_averagePlay hT one_half_pos fun i c => (h₀ i c).ge

-- If the action `b` is worse than `c`, but only against rationalizable actions of the others, then
-- it also disappears.
example [∀ i, Finite (G.strategy i)] {y : ℝ → G.mixedExtension.Profile} (hy : G.IsReplicatorPath y)
    (h₀ : ∀ i c, 0 < (y 0 i).weights c) {i : N} {b c : G.strategy i}
    (h : ∀ a : G.Profile, (∀ j, a j ∈ G.correlatedRationalizable j) →
      G.payoff (deviate a i b) i < G.payoff (deviate a i c) i) :
    Filter.Tendsto (fun t => (y t i).weights b) Filter.atTop (nhds 0) :=
  hy.tendsto_weights_zero_of_dominated (h₀ i) (p := .single c)
    (fun _ _ => hy.tendsto_weights_zero_of_notMem h₀) (by simpa only [iConvexComb_single] using h)

end Replicator

section Satisfaction

-- The payoffs of a profile are possible needs, and then this profile is a satisfaction equilibrium.
example {N : Type*} [DecidableEq N] (G : StrategicGame N ℝ) (σ : G.Profile) :
    (G.satisfactionGame (G.payoff σ)).IsNashEquilibrium σ :=
  StrategicGame.IsSatisfactionEquilibrium.isNashEquilibrium fun _ => le_rfl

end Satisfaction

section PlacesOnLine

-- With seven sellers there is an equilibrium, and nobody is there with more than one other seller.
example : ∃ x : Fin 7 → Set.Icc (0 : ℝ) 1, (placesGame (Fin 7)).IsNashEquilibrium x ∧
    ∀ i, Finset.card {j | (x j : ℝ) = x i} ≤ 2 := by
  obtain ⟨x, hx⟩ := (exists_isNashEquilibrium_places_iff 7).2 (by decide)
  exact ⟨x, hx, ((isNashEquilibrium_placesGame_iff x).1 hx).card_le_two fun j => (x j).2⟩

end PlacesOnLine

section StrongEquilibria

open StrategicGame

-- If one player gets the largest possible payoff, then only the other player of two can break it.
example {G : StrategicGame (Fin 2) ℝ} {p : G.Profile} (h : G.IsNashEquilibrium p)
    (hmax : ∀ q, G.payoff q 0 ≤ G.payoff p 0) : G.IsStrongEquilibrium p :=
  (isStrongEquilibrium_iff_of_card_eq_two (by simp)).2 ⟨h, fun q => ⟨0, hmax q⟩⟩

end StrongEquilibria

section DiscontinuousPayoffs

-- With continuous payoffs that are quasi-concave in the own action, two intervals are enough.
example {G : ConstrainedGame (Fin 2) (fun _ => ℝ) ℝ} (hA : ∀ i, G.actions i = Set.Icc 0 1)
    (hc : ∀ i, Continuous fun x => G.payoff x i)
    (hq : ∀ x i, QuasiconcaveOn ℝ (Set.Icc 0 1) (G.ownPayoff x i)) :
    ∃ σ, G.toStrategicGame.IsNashEquilibrium σ :=
  G.exists_isNashEquilibrium_of_quasiconcaveOn (fun i => by simp [hA])
    (fun i => by rw [hA]; exact isCompact_Icc) (fun i => (hc i).continuousOn)
    fun x _ i => by rw [hA]; exact hq x i

-- Every game with finitely many strategies satisfies Tian's condition if it has an equilibrium.
example {G : StrategicGame (Fin 2) ℝ} [∀ i, TopologicalSpace (G.strategy i)]
    [∀ i, Finite (G.strategy i)] [∀ i, Nonempty (G.strategy i)] {x : G.Profile}
    (hx : G.IsNashEquilibrium x) (z : G.Profile) (hz : ¬ G.IsNashEquilibrium z) :
    ∃ y : G.Profile, ∀ w, Relation.TransGen G.Upsets w y → G.Upsets w z := by
  obtain ⟨y, V, hV, h⟩ := StrategicGame.exists_isNashEquilibrium_iff_upsets.1 ⟨x, hx⟩ z hz
  exact ⟨y, fun w hw => h w hw z (mem_of_mem_nhds hV)⟩

end DiscontinuousPayoffs

section DiscontinuousMixed

-- Three sellers have no stable places, but an equilibrium with random places.
example : (¬ ∃ x, (placesGame (Fin 3)).IsNashEquilibrium x) ∧
    ∃ μ, (placesGame (Fin 3)).measureExtension.IsNashEquilibrium μ :=
  ⟨fun h => by simpa using (exists_isNashEquilibrium_places_iff 3).1 h,
    exists_isNashEquilibrium_measureExtension_placesGame (Fin 3)⟩

-- If all payoffs are continuous, then the same action is a safe reply.
example {G : StrategicGame (Fin 2) ℝ} [∀ i, MeasurableSpace (G.strategy i)]
    [∀ i, TopologicalSpace (G.strategy i)] [∀ i, OpensMeasurableSpace (G.strategy i)]
    [∀ i, MeasurableSingletonClass (G.strategy i)]
    (hG : ∀ i, Continuous fun x : (∀ i, G.strategy i) => G.payoff x i) : G.HasSafeReplies := by
  intro μ i a ε hε
  refine ⟨⟨.dirac a, inferInstance⟩, le_of_eq_of_le ?_ hε.le⟩
  convert! MeasureTheory.measureReal_empty
  refine iff_of_false (fun hx => hx ?_) id
  rename_i x
  have h : Continuous fun y : (∀ i, G.strategy i) => G.payoff (StrategicGame.deviate y i a) i :=
    (hG i).comp (continuous_id.update i continuous_const)
  simp only [MeasureTheory.ProbabilityMeasure.coe_mk, MeasureTheory.integral_dirac]
  have hlt : G.payoff (StrategicGame.deviate x i a) i - ε <
      G.payoff (StrategicGame.deviate x i a) i := sub_lt_self _ hε
  exact (h.continuousAt.eventually (eventually_gt_nhds hlt)).mono fun y hy => hy.le

end DiscontinuousMixed

section ThreeSellers

-- Three sellers have no stable places, but the random places in the middle half are stable.
example : (¬ ∃ x, (placesGame (Fin 3)).IsNashEquilibrium x) ∧
    (placesGame (Fin 3)).measureExtension.IsNashEquilibrium fun _ => middleHalf :=
  ⟨fun h => by simpa using (exists_isNashEquilibrium_places_iff 3).1 h,
    isNashEquilibrium_three_middleHalf⟩

-- The average place is the center of the line.
example : ∫ b : Set.Icc (0 : ℝ) 1, (b : ℝ)
    ∂(middleHalf : MeasureTheory.Measure (Set.Icc (0 : ℝ) 1)) = 1 / 2 := by
  rw [integral_middleHalf measurable_id', integral_id]
  norm_num

end ThreeSellers

section NondegenerateGames

-- A nondegenerate game has an equilibrium, without a fixed-point theorem.
example {A B : Type} [Finite A] [Finite B] [Nonempty A] [Nonempty B] {G : TwoPlayerGame A B ℝ}
    (hG : G.HasFewBestResponses) : ∃ μ, G.toStrategicGame.mixedExtension.IsNashEquilibrium μ :=
  Set.nonempty_of_ncard_ne_zero hG.odd_ncard_isNashEquilibrium.2.pos.ne'

end NondegenerateGames

section LargeGames

-- With one type of players and continuous payoffs, large games have pure almost-equilibria.
example {B : Type} [Fintype B] [Nonempty B] {v : B → Convexity.StdSimplex ℝ B → ℝ}
    (hv : ∀ b, Continuous (v b)) {ε : ℝ} (hε : 0 < ε) : ∃ n₀ : ℕ, ∀ n, n₀ ≤ n + 1 →
      ∃ σ, (distributionGame (N := Fin (n + 1)) (fun _ b => b) fun _ => v).IsApproxNashEquilibrium
        ε σ := by
  obtain ⟨n₀, h⟩ := exists_forall_card_exists_gain_le (V := {v})
    (fun _ => exists_forall_abs_sub_le_of_finite (Set.finite_singleton v) (by simpa using hv)) hε
  refine ⟨n₀, fun n hn => ?_⟩
  obtain ⟨σ, hσ⟩ := h (Fin (n + 1)) (fun _ b => b) (fun _ => v) (fun _ => hv) (by simpa using hn)
  exact ⟨σ, fun i b => (hσ i rfl b).2⟩

end LargeGames

section FreeEntry

-- If a party needs more than half of the votes, then at most one party survives.
example {N A : Type} [Fintype N] [Finite A] [LinearOrder A] {u : N → A → ℝ} {p : N → A}
    (hu : ∀ i, IsSinglePeaked (u i) (p i)) :
    ∃ X : Finset A, (∀ a, Fintype.card N < 2 * (partySupport u X a).ncard ↔ a ∈ X) ∧
      X.card ≤ 1 := by
  obtain ⟨X, hX⟩ := exists_isEntryEquilibrium (W := fun S => Fintype.card N < 2 * S.ncard)
    (fun S T h hS => hS.trans_le (Nat.mul_le_mul_left 2 (Set.ncard_le_ncard h))) hu
  refine ⟨X, hX, Finset.card_le_one.2 fun a ha b hb => ?_⟩
  by_contra hab
  have hdisj : Disjoint (partySupport u X a) (partySupport u X b) :=
    Set.disjoint_left.2 fun i h₁ h₂ => (h₁ b hb (Ne.symm hab)).not_gt (h₂ a ha hab)
  have h₁ := (hX a).2 ha
  have h₂ := (hX b).2 hb
  have h₃ := Set.ncard_union_eq hdisj
  have h₄ := Set.ncard_le_card (partySupport u X a ∪ partySupport u X b)
  rw [Nat.card_eq_fintype_card] at h₄
  omega

end FreeEntry

section ExpectedUtility

-- A planner who respects a single player has the same preference as this player.
example {E : Type} [AddCommGroup E] [Module ℝ E] {C : Set E} (hC : Convex ℝ C)
    {R S : E → E → Prop} (hR : IsLotteryPreference C R) (hS : IsLotteryPreference C S)
    (h : RespectsPreferences C (fun _ : Unit => R) S) {p q : E} (hp : p ∈ C) (hq : q ∈ C) :
    S p q ↔ R p q := by
  obtain ⟨U, -, hU, hsum⟩ := (respectsPreferences_iff_exists_sum hC (fun _ => hR) hS).1 h
  rw [hsum p hp q hq, hU () p hp q hq]
  simp

-- If all outcomes are equally good, then all lotteries are equally good.
example {O : Type} [Fintype O] [DecidableEq O] {R : (O → ℝ) → (O → ℝ) → Prop}
    (h : IsLotteryPreference (lotteries O) R)
    (h' : ∀ o o', R (Pi.single o 1) (Pi.single o' 1)) {p q : O → ℝ} (hp : p ∈ lotteries O)
    (hq : q ∈ lotteries O) : R p q := by
  obtain ⟨U, hU⟩ := isLotteryPreference_lotteries_iff.1 h
  have hle (o o' : O) : U o' ≤ U o := by
    simpa [Pi.single_apply] using
      (hU _ (single_mem_lotteries o) _ (single_mem_lotteries o')).1 (h' o o')
  rw [hU p hp q hq]
  rcases isEmpty_or_nonempty O with hO | ⟨⟨a⟩⟩
  · simp
  have hsum (r : O → ℝ) (hr : r ∈ lotteries O) : ∑ o, r o * U o = U a := by
    rw [Finset.sum_congr rfl fun o _ => by rw [(hle a o).antisymm (hle o a)], ← Finset.sum_mul,
      hr.2, one_mul]
  rw [hsum p hp, hsum q hq]

end ExpectedUtility

section SubjectiveProbability

-- If each state can replace each other state, then all states are equally likely.
example {E : Type} [AddCommGroup E] [Module ℝ E] {C : Set E} (hC : Convex ℝ C)
    {R : (Fin 2 → E) → (Fin 2 → E) → Prop} {π : Fin 2 → ℝ} {u : E → ℝ}
    (h : IsSubjectiveUtility C R π u)
    (hR : ∀ f g, R (f ∘ Equiv.swap 0 1) (g ∘ Equiv.swap 0 1) ↔ R f g) : π 0 = π 1 := by
  have h' : IsSubjectiveUtility C R (π ∘ Equiv.swap 0 1) u := by
    refine ⟨⟨fun s => h.mem_lotteries.1 _, ?_⟩, h.isLinearUtility, h.exists_lt,
      fun f hf g hg => ?_⟩
    · exact (Equiv.sum_comp _ π).trans h.mem_lotteries.2
    · rw [← hR, h.iff_le (f ∘ _) (fun s => hf _) (g ∘ _) fun s => hg _]
      simp [Fin.sum_univ_two, add_comm]
  simpa using congrFun (h.prob_eq hC h') 0

end SubjectiveProbability

section StochasticDominance

-- If `p` is better for all players who like money, then its mean is not smaller.
example {O : Type} [Fintype O] {p q x : O → ℝ} (hp : p ∈ lotteries O) (hq : q ∈ lotteries O)
    (h : ∀ t, ∑ o with x o ≤ t, p o ≤ ∑ o with x o ≤ t, q o) : ∑ o, q o * x o ≤ ∑ o, p o * x o :=
  (forall_monotone_iff hp hq x).2 h id monotone_id

-- A player who only counts the amount is risk averse.
example : IsRiskAverse Set.univ id :=
  (isRiskAverse_iff_concaveOn convex_univ).2 (concaveOn_id convex_univ)

end StochasticDominance

section AccidentLaw

-- Comparative negligence: the loss is shared equally if both take too little care.
example (P : AccidentProblem) {x₀ y₀ x y : NNReal} (h : P.IsEfficientCare x₀ y₀) :
    StrategicGame.IsNashEquilibrium (TwoPlayerGame.toStrategicGame
      (P.game fun x y => if x₀ ≤ x then 0 else if y₀ ≤ y then 1 else 1 / 2))
      ((P.game _).profile x y) ↔ x = x₀ ∧ y = y₀ := by
  refine AccidentProblem.IsNegligenceRule.isNashEquilibrium_iff (Y := y₀) ⟨fun x y hx => ?_,
    fun x y hx hy => ?_, fun x y => ?_⟩ h le_rfl
  · simp [hx]
  · simp [hx.not_ge, hy]
  · split_ifs <;> norm_num

end AccidentLaw

section ContractDamages

-- Both kinds of damages lead to the same investment if the best investment is unique.
example (K : DeliveryContract) {x y x' y' : NNReal}
    (hu : ∀ a b : NNReal, IsMaxOn (fun y : NNReal => K.value y - y) Set.univ a →
      IsMaxOn (fun y : NNReal => K.value y - y) Set.univ b → a = b)
    (h : (K.game K.value).toStrategicGame.IsNashEquilibrium ((K.game _).profile x y))
    (h' : (K.game fun y => y).toStrategicGame.IsNashEquilibrium ((K.game _).profile x' y')) :
    y = y' :=
  hu y y' (K.isNashEquilibrium_expectation_iff.1 h).2 (K.isNashEquilibrium_reliance_iff.1 h').2

end ContractDamages

section VoluntaryGifts

-- If it is best to spend nothing, then nobody gives anything.
example {b : Fin 2 → ℝ → ℝ} (hb : ∀ i, ConcaveOn ℝ (Set.Ici 0) (b i))
    (hmono : ∀ i, StrictMonoOn (b i) (Set.Ici 0)) {z : Fin 2 → NNReal}
    (hz : (giftGame b).IsNashEquilibrium z)
    (h : IsMaxOn (fun Y => ∑ i, b i Y - Y) (Set.Ici 0) 0) : ∑ i, (z i : ℝ) = 0 :=
  (total_gift_le_of_isNashEquilibrium hb hmono hz le_rfl h).antisymm
    (Finset.sum_nonneg fun i _ => (z i).2)

end VoluntaryGifts

section ChoiceFunctions

-- An option that is not chosen can be removed from the menu.
example {X : Type} [DecidableEq X] {C : Finset X → Finset X} (h : IsArrowChoice C)
    {A : Finset X} {x : X} (hx : x ∉ C A) (hA : A.Nonempty) : C (A.erase x) = C A := by
  obtain ⟨w, hw⟩ := h.nonempty A hA
  have hsub : C A ⊆ A.erase x := fun y hy =>
    Finset.mem_erase.2 ⟨fun hyx => hx (hyx ▸ hy), h.subset A hy⟩
  rw [h.inter _ A (Finset.erase_subset x A) ⟨w, Finset.mem_inter.2 ⟨hsub hw, hw⟩⟩]
  exact Finset.inter_eq_right.2 hsub

end ChoiceFunctions

section ThresholdPreference

-- A semiorder on a finite set stays a semiorder if the player's preference is turned around.
example {X : Type} [Finite X] {r : X → X → Prop} (h : IsSemiorder r) :
    IsSemiorder fun x y => r y x := by
  obtain ⟨u, hu⟩ := isSemiorder_iff_of_finite.1 h
  refine isSemiorder_iff_of_finite.2 ⟨fun x => -u x, fun x y => (hu y x).trans ?_⟩
  constructor <;> intro _ <;> linarith

end ThresholdPreference

section RiskDominance

open TwoPlayerGame

-- If both players lose more by leaving the first equilibrium, then it risk-dominates.
example {G : TwoPlayerGame Bool Bool ℝ} {R : TwoPlayerGame Bool Bool ℝ → SignType}
    (hR : IsRiskOrder R) (hG : G.IsCoordination) (h₁ : G.loss₁ false < G.loss₁ true)
    (h₂ : G.loss₂ false < G.loss₂ true) : R G = 1 := by
  rw [hR.eq_riskOrder hG, riskOrder_eq_one_iff]
  exact mul_lt_mul'' h₁ h₂ (hG false).1.le (hG false).2.le

end RiskDominance

section OrdinalUtility

-- A utility function never makes a cycle of three preferences.
example {X : Type*} {r : X → X → Prop} {u : X → ℝ} (hu : ∀ x y, r x y ↔ u y < u x) {x y z : X}
    (hxy : r x y) (hyz : r y z) : ¬ r z x := by
  obtain ⟨h₁, h₂, -⟩ := exists_utility_iff.1 ⟨u, hu⟩
  exact fun hzx => (h₂ x y z hxy).elim (fun h => h₁ x z h hzx) fun h => h₁ y z hyz h

end OrdinalUtility

section ComparativeProbability

-- Comparisons that come from probabilities have no cycles.
example {S : Type*} [Fintype S] [DecidableEq S] {P : Finset S → Finset S → Prop}
    (h : IsComparativeProbability P) {A B C : Finset S} (hAB : P A B) (hBC : P B C) : P A C := by
  obtain ⟨π, -, hπ⟩ := isComparativeProbability_iff.mp h
  rw [hπ] at hAB hBC ⊢
  exact hBC.trans hAB

end ComparativeProbability

section PartialPreference

-- A group that only decides together acts as if it had one utility function.
example {ι : Type*} [Finite ι] [Nonempty ι] (u : ι → (Fin 3 → ℝ) →ₗ[ℝ] ℝ) :
    ∃ v : (Fin 3 → ℝ) →ₗ[ℝ] ℝ, ∀ p ∈ lotteries (Fin 3), ∀ q ∈ lotteries (Fin 3),
      (∀ i, u i q < u i p) → v q < v p :=
  (isPartialLotteryPreference_of_forall u).exists_linearMap (convex_lotteries _)

end PartialPreference

section ComparisonUtility

-- Expected utility is the special case in which all weights are one.
example {O : Type*} [Fintype O] (U : O → ℝ) : IsComparisonUtility (lotteries O)
    fun p q => (∑ o, p o * U o) - ∑ o, q o * U o := by
  refine ⟨fun p _ q _ => by ring, fun q _ p _ r _ t _ _ => ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib, mul_assoc,
    ← Finset.mul_sum]
  ring

-- Two players with such preferences always have an equilibrium.
example {φ : Bool → (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ}
    (h : ∀ i, IsComparisonUtility (lotteries (Fin 3)) (φ i)) (g : (Bool → Bool) → Fin 3) :
    ∃ μ : Bool → MixedStrategy Bool, ∀ i (p : MixedStrategy Bool),
      0 ≤ φ i (mixedOutcome (fun s => Pi.single (g s) 1) μ)
        (mixedOutcome (fun s => Pi.single (g s) 1) (Function.update μ i p)) :=
  IsComparisonUtility.exists_equilibrium (convex_lotteries _) h fun _ => single_mem_lotteries _

end ComparisonUtility

section BuyingRights

-- Without liability, the victim pays the whole cost of care, if care is efficient.
example {c d : ℝ} (hc : 0 < c) (hcd : c < d) {o : BargainOverCare.Contract}
    {r : BargainOverCare.Contract → BargainOverCare.Reply}
    (h : BargainOverCare.IsEquilibrium ⟨c, d, 0⟩ o r) :
    BargainOverCare.victimCost ⟨c, d, 0⟩ o (r o) = c := by
  rw [h.outcome.2.1]
  simp [hcd.le, hc.le]

end BuyingRights

section LawMaking

-- If the status quo is the ideal point of the Senate, then no law changes it.
example {V W : Type} (L : Lawmakers V W) (hP : L.president ≤ L.house) (hH : L.house ≤ L.senate)
    {σ : LawPlan} (h : L.IsLegislation L.senate σ) : σ.law L.senate σ.propose = L.senate := by
  rw [h.law_propose_eq hP hH le_rfl, two_mul, add_sub_cancel_right, max_eq_right hH]

end LawMaking

section SavageProbability

-- If the comparisons are fine, then a fair coin can be made from the states.
example {S : Type*} {P : Set S → Set S → Prop} (h : IsFineComparison P) :
    ∃ B : Set S, ¬ P B Bᶜ ∧ ¬ P Bᶜ B := by
  obtain ⟨B, -, h₁, h₂⟩ := h.exists_half Set.univ
  rw [← Set.compl_eq_univ_sdiff] at h₁ h₂
  exact ⟨B, h₁, h₂⟩

end SavageProbability

section SavageUtility

-- A player who satisfies Savage's conditions has a fair coin: a bet on an event is as good as a bet
-- on the other states.
example {S X : Type*} {P : (S → X) → (S → X) → Prop} (h : IsSavagePreference P) {x y : X}
    (hxy : P (fun _ => x) fun _ => y) :
    ∃ B : Set S, ¬ P (bet x B y) (bet x Bᶜ y) ∧ ¬ P (bet x Bᶜ y) (bet x B y) := by
  obtain ⟨B, -, h₁, h₂⟩ := (h.isFineComparison hxy).exists_half Set.univ
  rw [← Set.compl_eq_univ_sdiff] at h₁ h₂
  exact ⟨B, h₁, h₂⟩

-- With finitely many states, no preference satisfies all conditions.
example {X : Type*} (P : (Fin 3 → X) → (Fin 3 → X) → Prop) : ¬ IsSavagePreference P := by
  intro h
  obtain ⟨x, y, hxy⟩ := h.nontrivial
  have := (h.isFineComparison hxy).infinite
  exact not_finite (Fin 3)

end SavageUtility

section SavageIntegral

-- If the outcomes are numbers, then the utility is bounded. So the utility `n` for the outcome `n`
-- is not possible.
example {S : Type*} {P : (S → ℕ) → (S → ℕ) → Prop} (h : IsSavagePreference P)
    (h₇ : IsDominancePreference P) : ∃ u : ℕ → ℝ, (∃ M, ∀ n, |u n| ≤ M) ∧
      ∀ m n, P (fun _ => m) (fun _ => n) ↔ u n < u m := by
  obtain ⟨π, u, hπ, -, hb, hu⟩ := h.exists_meanValue h₇
  exact ⟨u, hb, fun m n => by rw [hu, hπ.meanValue_const, hπ.meanValue_const]⟩

end SavageIntegral

section ProbabilisticVoting

-- With one voter, both candidates choose the favorite position of this voter.
example {X : Set ℝ} {u : ℝ → ℝ} (hu : StrictConcaveOn ℝ X u) {x y : ℝ} (hx : x ∈ X) (hy : y ∈ X)
    (h : IsSaddlePointOn X X (election (fun (_ : Unit) s t => s - t) fun _ => u).cost y x) :
    x = y ∧ IsMaxOn u X x := by
  have := eq_and_isMaxOn_sum_of_isSaddlePointOn (q := fun t => t) (q' := fun _ => 1)
    hasDerivAt_id' (fun _ => one_pos) (fun _ : Unit => hu) hx hy h
  simpa using this

end ProbabilisticVoting
