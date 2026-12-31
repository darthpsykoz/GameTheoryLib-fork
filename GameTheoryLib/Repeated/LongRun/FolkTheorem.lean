module

public import GameTheoryLib.Repeated.LongRun.Defs

import GameTheoryLib.Repeated.Discounted.MixedBlock
import GameTheoryLib.Repeated.Finite.FolkTheorem
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The folk theorem for the long run

Every feasible payoff vector that gives everybody at least the minmax value is the payoff of a
uniform equilibrium. The players follow a path with these average payoffs. If somebody deviates,
then the others punish this player forever, and in each round a little harder than before. For
finitely many actions, there are no other equilibrium payoffs.
-/

namespace GameTheoryLib

public section

open Filter StrategicGame Topology

variable {N : Type*} [DecidableEq N] {S : StrategicGame N ℝ}

namespace StrategicGame

/-- The sum of the payoffs of a player who deviates from a path with punishments. -/
private theorem sum_deviate_plan_le {x : ℕ → S.Profile} {p : N → ℕ → S.Profile} {i : N}
    {v M D : ℝ} {e : ℕ → ℝ} (hM : ∀ a, |S.payoff a i| ≤ M) (hv : |v| ≤ M) (he : ∀ t, 0 ≤ e t)
    (hx : ∀ n : ℕ, ∑ t ∈ Finset.range n, S.payoff (x t) i ≤ n * v + D)
    (hp : ∀ t b, S.payoff (deviate (p i t) i b) i ≤ v + e t) (T : ℕ)
    (τ : (S.finitelyRepeated T).strategy i) :
    ∑ t ∈ Finset.range T, S.payoff (S.play (deviate (FinitelyRepeated.plan x ⊤ p T) i τ) t) i ≤
      T * v + (D + 2 * M + ∑ t ∈ Finset.range T, e t) := by
  have hM₀ : 0 ≤ M := (abs_nonneg v).trans hv
  have hE : 0 ≤ ∑ t ∈ Finset.range T, e t := Finset.sum_nonneg fun t _ => he t
  have hfollow (h : ∀ t < T, S.play (deviate (FinitelyRepeated.plan x ⊤ p T) i τ) t = x t) :
      ∑ t ∈ Finset.range T,
        S.payoff (S.play (deviate (FinitelyRepeated.plan x ⊤ p T) i τ) t) i ≤
          T * v + (D + 2 * M + ∑ t ∈ Finset.range T, e t) := by
    rw [Finset.sum_congr rfl fun t ht => by rw [h t (Finset.mem_range.1 ht)]]
    linarith [hx T]
  rcases FinitelyRepeated.play_deviate_plan (x := x) (C := ⊤) (p := p) i τ with
    h | ⟨k, -, hbefore, -, hafter⟩
  · exact hfollow fun t _ => h t (ENat.natCast_lt_top t)
  · rcases le_or_gt T k with hk | hk
    · exact hfollow fun t ht => hbefore t (ht.trans_le hk)
    · rw [← Finset.sum_range_add_sum_Ico _ hk.le, Finset.sum_eq_sum_Ico_succ_bot hk,
        Finset.sum_congr rfl fun t ht => by rw [hbefore t (Finset.mem_range.1 ht)]]
      have h₁ := (abs_le.1 (hM (S.play (deviate (FinitelyRepeated.plan x ⊤ p T) i τ) k))).2
      have h₂ : ∑ t ∈ Finset.Ico (k + 1) T,
          S.payoff (S.play (deviate (FinitelyRepeated.plan x ⊤ p T) i τ) t) i ≤
            ∑ t ∈ Finset.Ico (k + 1) T, (v + e t) := Finset.sum_le_sum fun t ht => by
        obtain ⟨b, hb⟩ := hafter t (Finset.mem_Ico.1 ht).1
        rw [hb]
        exact hp t b
      have h₃ : ∑ t ∈ Finset.Ico (k + 1) T, e t ≤ ∑ t ∈ Finset.range T, e t :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun t ht => Finset.mem_range.2
          (Finset.mem_Ico.1 ht).2) fun t _ _ => he t
      rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul,
        Nat.cast_sub hk] at h₂
      push_cast at h₂
      linarith [hx k, (abs_le.1 hv).1]

/-- **The folk theorem for the long run**, for pure actions. Every feasible payoff vector that gives
everybody at least the minmax value is the payoff of a uniform equilibrium.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Theorems 13.17, 13.19 and 13.31. The
book has finitely many actions, and mixed actions that are not observed. -/
theorem exists_isUniformEquilibrium [Finite N] (hb : ∀ i, S.BoundedPayoff i) {v : N → ℝ}
    (hv : v ∈ S.feasiblePayoffs) (hm : ∀ i, S.pureMinmax i ≤ v i) :
    ∃ σ, S.IsUniformEquilibrium σ v := by
  let := Fintype.ofFinite N
  obtain ⟨y, hy⟩ := FinitelyRepeated.exists_path hv
  have hS : Nonempty S.Profile := ⟨y 0⟩
  let e (t : ℕ) : ℝ := 1 / (t + 1)
  have he (t : ℕ) : 0 < e t := by positivity
  choose p d hd hp using fun (i : N) (t : ℕ) => exists_punishment_of_pureMinmax_lt (S := S) (hb i)
    (lt_add_of_pos_right (S.pureMinmax i) (he t))
  have havg : Tendsto (fun T : ℕ => (∑ t ∈ Finset.range T, e t) / T) atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).cesaro.congr fun T => by
      rw [div_eq_inv_mul]
  refine ⟨FinitelyRepeated.plan y ⊤ p 0, fun i => ?_⟩
  obtain ⟨M, hM⟩ := hb i
  set D := ((Fintype.card N : ℝ) + 1) ^ 2 * M
  have hconst (K : ℝ) : Tendsto (fun T : ℕ => K / T) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  constructor
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (.of_forall fun T => norm_nonneg _) ?_ (hconst D)
    filter_upwards [eventually_gt_atTop 0] with T hT
    have hT' : (0 : ℝ) < T := Nat.cast_pos.2 hT
    have h : (S.finitelyRepeated T).payoff (FinitelyRepeated.plan y ⊤ p T) i - v i =
        (∑ t ∈ Finset.range T, S.payoff (y t) i - T * v i) / T := by
      rw [FinitelyRepeated.payoff_eq, sub_div, mul_div_cancel_left₀ _ hT'.ne']
      simp only [FinitelyRepeated.play_plan]
    refine (congrArg norm h).trans_le ?_
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hT']
    exact div_le_div_of_nonneg_right (hy i M hM T) hT'.le
  · intro ε hε
    have hlim := (hconst (D + 2 * M)).add havg
    rw [add_zero] at hlim
    filter_upwards [hlim.eventually (gt_mem_nhds hε), eventually_gt_atTop 0] with T h hT τ
    have hT' : (0 : ℝ) < T := Nat.cast_pos.2 hT
    have hsum := sum_deviate_plan_le (x := y) (p := p) (i := i) (e := e) (D := D) hM
      (abs_le_of_mem_feasiblePayoffs hM hv) (fun t => (he t).le)
      (fun n => by linarith [(abs_le.1 (hy i M hM n)).2])
      (fun t b => (hp i t b).trans ((hd i t).le.trans (add_le_add (hm i) le_rfl))) T τ
    refine (FinitelyRepeated.payoff_eq (deviate (FinitelyRepeated.plan y ⊤ p T) i τ) i).trans_le ?_
    rw [div_le_iff₀ hT']
    rw [← add_div, div_lt_iff₀ hT'] at h
    linarith

/-- **The equilibrium payoffs of the long run.** If the set of feasible payoffs is closed, then the
payoffs of long-run equilibria are the feasible payoffs that give everybody at least the minmax
value.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Theorem 13.17, for pure actions. -/
theorem exists_isLongRunEquilibrium_iff [Finite N] (hb : ∀ i, S.BoundedPayoff i)
    (hc : IsClosed S.feasiblePayoffs) {v : N → ℝ} :
    (∃ σ, S.IsLongRunEquilibrium σ v) ↔ v ∈ S.feasiblePayoffs ∧ ∀ i, S.pureMinmax i ≤ v i :=
  ⟨fun ⟨_, h⟩ => ⟨hc.closure_eq ▸ h.mem_closure, fun i => h.pureMinmax_le (hb i)⟩, fun ⟨h, hm⟩ =>
    (exists_isUniformEquilibrium hb h hm).imp fun _ h => h.isLongRunEquilibrium⟩

/-- Long-run equilibria and uniform equilibria have the same payoffs, if the set of feasible payoffs
is closed. -/
theorem exists_isUniformEquilibrium_iff [Finite N] (hb : ∀ i, S.BoundedPayoff i)
    (hc : IsClosed S.feasiblePayoffs) {v : N → ℝ} :
    (∃ σ, S.IsUniformEquilibrium σ v) ↔ ∃ σ, S.IsLongRunEquilibrium σ v :=
  ⟨fun h => h.imp fun _ h => h.isLongRunEquilibrium, fun h =>
    let ⟨h, hm⟩ := (exists_isLongRunEquilibrium_iff hb hc).1 h
    exists_isUniformEquilibrium hb h hm⟩

omit [DecidableEq N] in
/-- With finitely many action profiles, the set of feasible payoffs is closed. -/
theorem isClosed_feasiblePayoffs [Finite S.Profile] : IsClosed S.feasiblePayoffs :=
  (Set.finite_range S.payoff).isClosed_convexHull ℝ

end StrategicGame

end

end GameTheoryLib
