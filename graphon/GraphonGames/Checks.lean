import GraphonGames.Equilibrium
import GraphonGames.External
import GraphonGames.Network
import GraphonGames.Pullback
import Graphon.Step

/-!
# Uses of the main theorems and audit of their axioms

The build fails if one of the main theorems uses an axiom beyond the three standard ones.
-/

open MeasureTheory GraphonGames unitInterval

/-- Every finite graph gives a graphon game on the unit interval, through its step graphon. With
peer effect `β < 1` in absolute value and no constraints, it has exactly one equilibrium. -/
example {n : ℕ} [NeZero n] (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] {β θ : ℝ}
    (hβ : |β| < 1) :
    ∃! s, (lqGame (Graphon.ofSimpleGraph H).toLp β (fun _ : I => θ) Set.univ).IsNashEquilibrium
      s := by
  have h : |β| * ‖(kernelOp (Graphon.ofSimpleGraph H).toLp :
      Lp ℝ 2 (volume : Measure I) →L[ℝ] Lp ℝ 2 volume)‖ < 1 :=
    (mul_le_of_le_one_right (abs_nonneg β) (Graphon.norm_kernelOp_toLp_le_one _)).trans_lt hβ
  have key := fun s => isNashEquilibrium_lqGame_iff (s := s) (measurable_const (a := θ))
    (memLp_const θ) isClosed_univ convex_univ h (.of_forall fun _ => Set.mem_univ _)
  exact ⟨_, (key _).mpr rfl, fun t ht => (key t).mp ht⟩

/-- With actions in a bounded interval, an equilibrium exists for every strength of the peer
effect. -/
example (W : GraphonI) (β : ℝ) :
    ∃ s, (lqGame W.toLp β (fun x : I => (x : ℝ)) (Set.Icc 0 1)).IsNashEquilibrium s :=
  (isRegular_lqGame (by fun_prop) isClosed_Icc (convex_Icc 0 1)
    ⟨0, by simp⟩).exists_isNashEquilibrium (r := 1) fun _ a ha => by
      rw [Real.norm_of_nonneg ha.1]
      exact ha.2

/-- info: 'GraphonGames.isCompactOperator_kernelOp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GraphonGames.isCompactOperator_kernelOp

/-- info: 'GraphonGames.exists_nonneg_kernelOp_eq_norm_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GraphonGames.exists_nonneg_kernelOp_eq_norm_smul

/-- info: 'GraphonGames.measurable_of_isMaxOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GraphonGames.measurable_of_isMaxOn

/-- info: 'GraphonGames.GraphonGame.IsRegular.existsUnique_isNashEquilibrium' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GraphonGames.GraphonGame.IsRegular.existsUnique_isNashEquilibrium

/-- info: 'GraphonGames.GraphonGame.IsRegular.exists_isNashEquilibrium' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GraphonGames.GraphonGame.IsRegular.exists_isNashEquilibrium

/-- info: 'GraphonGames.GraphonGame.IsRegular.norm_sub_le_of_isNashEquilibrium' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GraphonGames.GraphonGame.IsRegular.norm_sub_le_of_isNashEquilibrium

/-- info: 'GraphonGames.GraphonGame.IsRegular.tendsto_of_isNashEquilibrium' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GraphonGames.GraphonGame.IsRegular.tendsto_of_isNashEquilibrium

/-- info: 'GraphonGames.GraphonGame.IsRegular.isNashEquilibrium_pullback_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GraphonGames.GraphonGame.IsRegular.isNashEquilibrium_pullback_iff

/-- info: 'GraphonGames.isNashEquilibrium_networkGame_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GraphonGames.isNashEquilibrium_networkGame_iff

/-- info: 'GraphonGames.isNashEquilibrium_lqGame_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GraphonGames.isNashEquilibrium_lqGame_iff

/-- info: 'GraphonGames.bonacich_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GraphonGames.bonacich_nonneg

/-- info: 'GraphonGames.norm_kernelOp_pow_three_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GraphonGames.norm_kernelOp_pow_three_le

/-- info: 'GraphonGames.existsUnique_isNashEquilibrium_onGraphon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GraphonGames.existsUnique_isNashEquilibrium_onGraphon

/-- info: 'GraphonGames.tendsto_equilibrium_of_cutNorm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GraphonGames.tendsto_equilibrium_of_cutNorm

/-- info: 'GraphonGames.isNashEquilibrium_constGraphon_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GraphonGames.isNashEquilibrium_constGraphon_iff
