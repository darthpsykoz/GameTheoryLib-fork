module

public import GameTheoryLib.MathlibExtras.StdSimplex
public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.Linarith

/-!
# Drift bounds for Markov chains

Let `V ≥ 0` be a function on the states of a Markov chain. In each step, let the average of `V` go
down by at least `b x` at the state `x`, up to an error `C`. Then the average of `b` along the chain
is at most `C` in the long run. The set of states can be infinite, but each step has only finitely
many outcomes.
-/

namespace GameTheoryLib.MathlibExtras

public section

open Convexity

variable {X : Type*} {P : X → StdSimplex ℝ X} {V b : X → ℝ} {C : ℝ}

/-- **Drift bound.** The sum of the averages of `b` in the first `n` steps is at most the value of
`V` at the start plus `n * C`. -/
theorem sum_iterate_iConvexComb_le (hV : ∀ x, 0 ≤ V x)
    (h : ∀ x, (P x).iConvexComb V + b x ≤ V x + C) (p : StdSimplex ℝ X) (n : ℕ) :
    ∑ t ∈ Finset.range n, ((fun q : StdSimplex ℝ X => q.iConvexComb P)^[t] p).iConvexComb b ≤
      p.iConvexComb V + n * C := by
  suffices hn : ∑ t ∈ Finset.range n,
        ((fun q : StdSimplex ℝ X => q.iConvexComb P)^[t] p).iConvexComb b +
      ((fun q : StdSimplex ℝ X => q.iConvexComb P)^[n] p).iConvexComb V ≤
      p.iConvexComb V + n * C by
    have h₀ : 0 ≤ ((fun q : StdSimplex ℝ X => q.iConvexComb P)^[n] p).iConvexComb V :=
      (iConvexComb_const _ (0 : ℝ)).symm.trans_le (iConvexComb_mono fun x _ => hV x)
    linarith
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Function.iterate_succ_apply']
    generalize (fun q : StdSimplex ℝ X => q.iConvexComb P)^[n] p = q at ih ⊢
    have hq := iConvexComb_mono (p := q) fun x _ => h x
    rw [iConvexComb_add, iConvexComb_add_const, iConvexComb_assoc] at hq
    push_cast
    linarith

end

end GameTheoryLib.MathlibExtras
