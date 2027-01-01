module

public import GameTheoryLib.ExtensiveForm.AgentForm
public import GameTheoryLib.ExtensiveForm.QuasiPerfect
public import GameTheoryLib.MathlibExtras.Mixture
public import GameTheoryLib.MathlibExtras.SimplexTopology

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Do you trust yourself on a mountain path?

A hiker can take the bus or walk. On the way, there is a junction with a right path and a wrong one.
The hiker only wants to arrive. The bus always arrives, and so does the right path.

To walk and then take the right path is a quasi-perfect equilibrium (`isQuasiPerfect_walk`). The
hiker knows that other people make mistakes, but here are no other people.

This changes if each decision has its own agent, who expects small mistakes of the other agent. Then
the first agent never walks in a perfect equilibrium (`weights_walk_eq_zero`).

Reference: Hillas & Kohlberg, *Foundations of Strategic Equilibrium*, in: *Handbook of Game Theory*
3 (2002), ch. 42, §10.4, for the idea. The game is our own.
-/

open Convexity Filter
open scoped Topology

namespace GameTheoryLib.Examples.MountainPath

@[expose] public section

open ExtensiveGame MathlibExtras

/-- There is one player with two decisions: at home (`false`) and at the junction (`true`). The
answer `true` means to walk, and to take the right path. -/
def info : InformationSets Unit where
  label _ := Bool
  action _ _ := Bool

/-- The hiker arrives on the right path, and not on the wrong one. -/
noncomputable def arrival (right : Bool) : GameTree info :=
  .terminal fun _ => if right = true then 1 else 0

/-- The situation at the junction. -/
noncomputable def junction : GameTree info := .decision () true fun right => arrival right

/-- The hiker walks to the junction, or takes the bus and arrives. -/
noncomputable def afterHome (walk : Bool) : GameTree info :=
  if walk = true then junction else .terminal fun _ => 1

/-- The hiker decides at home, and maybe at the junction. -/
noncomputable def game : ExtensiveGame Unit where
  info := info
  tree := .decision () false fun walk => afterHome walk
  occurs := by
    rintro ⟨⟩ (h : Bool)
    cases h
    · exact Or.inl rfl
    · exact Or.inr ⟨true, Or.inl rfl⟩

/-- An average over two answers. -/
private theorem average (p : MixedStrategy Bool) (f : Bool → ℝ) :
    p.iConvexComb f = p.weights true * f true + p.weights false * f false := by
  rw [iConvexComb_eq_univ_sum, Fintype.sum_bool]

private theorem sum_weights (p : MixedStrategy Bool) : p.weights true + p.weights false = 1 := by
  have h := average p fun _ => 1
  rw [iConvexComb_const, mul_one, mul_one] at h
  exact h.symm

/-- The probability that the hiker answers `true` at home or at the junction. -/
noncomputable def yes (b : game.BehavioralProfile) (h : Bool) : ℝ :=
  (b () h : MixedStrategy Bool).weights true

private theorem yes_mem (b : game.BehavioralProfile) (h : Bool) : 0 ≤ yes b h ∧ yes b h ≤ 1 := by
  have h₁ := sum_weights (b () h)
  have h₂ : 0 ≤ (b () h : MixedStrategy Bool).weights false := StdSimplex.weights_nonneg _
  exact ⟨StdSimplex.weights_nonneg _, (le_add_of_nonneg_right h₂).trans_eq h₁⟩

private theorem behavioralPayoff_junction (b : game.BehavioralProfile) :
    junction.behavioralPayoff b () = yes b true := by
  refine (average (b () true) fun right => (arrival right).behavioralPayoff b ()).trans ?_
  change _ * (1 : ℝ) + _ * (0 : ℝ) = _
  rw [mul_one, mul_zero, add_zero]
  rfl

private theorem behavioralPayoff_tree (b : game.BehavioralProfile) :
    game.tree.behavioralPayoff b () = yes b false * yes b true + (1 - yes b false) := by
  refine (average (b () false) fun walk => (afterHome walk).behavioralPayoff b ()).trans ?_
  change _ * junction.behavioralPayoff b () + _ * (1 : ℝ) = _
  rw [behavioralPayoff_junction, mul_one, ← sum_weights (b () false)]
  exact congrArg _ (add_sub_cancel_left _ _).symm

private theorem noAbsentMindedness (i : Unit) : game.tree.NoAbsentMindedness i := by
  rintro (a : Bool)
  cases a
  · exact ⟨fun _ h => h.elim, trivial⟩
  · refine ⟨fun _ h => ?_, fun _ => ⟨fun _ h => h.elim, trivial⟩⟩
    obtain h | ⟨_, h⟩ := h
    · exact Bool.false_ne_true (eq_of_heq (Sigma.mk.inj_iff.1 h).2)
    · exact h.elim

/-- The hiker walks and takes the right path. -/
noncomputable def walk : game.BehavioralProfile := fun _ _ => StdSimplex.single (R := ℝ) true

/-- The hiker gives the wrong answer with the probability `r`. -/
noncomputable def tremble (r : ℝ) : game.BehavioralProfile := fun _ _ =>
  (mix (StdSimplex.single (R := ℝ) true) (StdSimplex.single (R := ℝ) false) r : MixedStrategy Bool)

private theorem isOptimalAt_walk (b : game.BehavioralProfile) (h : Bool) :
    IsOptimalAt b () h (walk ()) := by
  intro γ
  have hγ := yes_mem (Function.update b () γ)
  have hw (h : Bool) : yes (Function.update b () (walk ())) h = 1 := by
    have h₁ : Function.update b () (walk ()) () h = walk () h :=
      congrFun (Function.update_self ..) h
    refine (congrArg (fun p : MixedStrategy Bool => p.weights true) h₁).trans ?_
    exact Finsupp.single_eq_same
  have hj (F : GameTree info → ℝ) :
      game.tree.visitSum b () true F = (b () false : MixedStrategy Bool).weights true *
        F junction := by
    have h₀ : (⟨(), false⟩ : Σ _ : Unit, Bool) ≠ ⟨(), true⟩ := by simp
    have h₁ : junction.visitSum b () true F = F junction :=
      GameTree.visitSum_decision_self (fun _ => ⟨fun _ (h : (arrival _).Occurs _) => False.elim h,
        trivial⟩) b F
    refine (congrArg₂ (· + ·) (ite_eq_right h₀) (average (b () false) fun walk =>
      (afterHome walk).visitSum b () true F)).trans ?_
    change 0 + (_ * junction.visitSum b () true F + _ * (0 : ℝ)) = _
    rw [h₁, mul_zero, add_zero, zero_add]
    rfl
  cases h
  · refine (GameTree.visitSum_decision_self (noAbsentMindedness ()) _ _).trans_le
      (le_of_le_of_eq ?_ (GameTree.visitSum_decision_self (noAbsentMindedness ()) _ _).symm)
    refine (behavioralPayoff_tree _).trans_le (le_of_le_of_eq ?_ (behavioralPayoff_tree _).symm)
    rw [hw, hw]
    nlinarith [hγ false, hγ true]
  · refine (hj _).trans_le (le_of_le_of_eq ?_ (hj _).symm)
    refine mul_le_mul_of_nonneg_left ?_ (yes_mem b false).1
    rw [behavioralPayoff_junction, behavioralPayoff_junction, hw]
    exact (hγ true).2

/-- To walk is a quasi-perfect equilibrium, because nobody else can make a mistake. -/
theorem isQuasiPerfect_walk : IsQuasiPerfect walk := by
  let r (k : ℕ) : ℝ := 1 / ((k + 1 : ℕ) + 1)
  have hr₀ (k) : 0 < r k := by positivity
  have hr₁ (k) : r k < 1 := by
    rw [div_lt_one (by positivity)]
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hr : Tendsto r atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat (f := fun k : ℕ => (1 : ℝ) / (k + 1)) 1).2
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hp (k) (a : Bool) : (mix (StdSimplex.single (R := ℝ) true) (StdSimplex.single (R := ℝ) false)
      (r k) : MixedStrategy Bool).weights a = if a = true then 1 - r k else r k := by
    rw [weights_mix _ _ ⟨(hr₀ k).le, (hr₁ k).le⟩]
    cases a <;> simp
  refine ⟨fun k => tremble (r k), fun k _ _ (a : Bool) => ?_, ?_, fun k _ h =>
    isOptimalAt_walk _ h⟩
  · refine lt_of_lt_of_eq ?_ (hp k a).symm
    split_ifs
    exacts [sub_pos.2 (hr₁ k), hr₀ k]
  · refine tendsto_pi_nhds.2 fun _ => tendsto_pi_nhds.2 fun _ => ?_
    refine (StdSimplex.isEmbedding_toFun_comp_weights ℝ Bool).tendsto_nhds_iff.2
      (tendsto_pi_nhds.2 fun a => ?_)
    refine (tendsto_congr fun k => hp k a).2 ?_
    change Tendsto _ _ (𝓝 ((StdSimplex.single (R := ℝ) true).weights a))
    cases a
    · simpa using hr
    · simpa using hr.const_sub 1

instance : Fintype (Σ i, game.info.label i) := inferInstanceAs (Fintype (Σ _ : Unit, Bool))

instance : DecidableEq (Σ i, game.info.label i) := inferInstanceAs (DecidableEq (Σ _ : Unit, Bool))

private theorem eq_zero_of_le {p q z : ℝ} (h₁ : q + z = 1) (hz : 0 < z) (hp : 0 ≤ p)
    (h : 0 * q + (1 - 0) ≤ p * q + (1 - p)) : p = 0 := by
  refine hp.antisymm' (le_of_not_gt fun h' => ?_)
  nlinarith [mul_pos h' hz]

/-- If each decision has its own agent, then the first agent never walks in a perfect
equilibrium. -/
theorem weights_walk_eq_zero {σ : game.agentForm.mixedExtension.Profile}
    (hσ : game.agentForm.IsPerfectEquilibrium σ) :
    (σ ⟨(), (false : Bool)⟩ : MixedStrategy Bool).weights true = 0 := by
  obtain ⟨ν, hpos, -, hbest⟩ := StrategicGame.isPerfectEquilibrium_iff.1 hσ
  have hpay (p : MixedStrategy Bool) : game.agentForm.mixedExtension.payoff
      (StrategicGame.deviate (G := game.agentForm.mixedExtension) (ν 0) ⟨(), (false : Bool)⟩ p)
        ⟨(), (false : Bool)⟩ =
          p.weights true * (ν 0 ⟨(), (true : Bool)⟩ : MixedStrategy Bool).weights true +
            (1 - p.weights true) := by
    refine ((iConvexComb_independentProduct _ _).symm.trans
      (GameTree.iConvexComb_expectedPayoff _ noAbsentMindedness ())).trans ?_
    exact behavioralPayoff_tree _
  have h := ((hpay _).symm.trans_le (hbest 0 ⟨(), (false : Bool)⟩
    (StdSimplex.single (R := ℝ) false))).trans_eq (hpay _)
  have h₁ := sum_weights (ν 0 ⟨(), (true : Bool)⟩)
  have h₂ : 0 < (ν 0 ⟨(), (true : Bool)⟩ : MixedStrategy Bool).weights false := hpos 0 _ false
  have h₃ : 0 ≤ (σ ⟨(), (false : Bool)⟩ : MixedStrategy Bool).weights true :=
    StdSimplex.weights_nonneg _
  have h₄ : (StdSimplex.single (R := ℝ) false).weights true = 0 :=
    Finsupp.single_eq_of_ne (by simp)
  replace h := (congrArg (fun x => x * (ν 0 ⟨(), (true : Bool)⟩ : MixedStrategy Bool).weights true +
    (1 - x)) h₄).symm.trans_le h
  beta_reduce at h
  exact eq_zero_of_le h₁ h₂ h₃ h

end

end GameTheoryLib.Examples.MountainPath
