module

public import GameTheoryLib.NormalForm.Potential.LogitPlay
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import GameTheoryLib.MathlibExtras.SlowChain
import GameTheoryLib.MathlibExtras.StationaryLaw
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Piecewise
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# How long players who sometimes make mistakes need

As in `LogitPlay`, one player is drawn in each step and chooses a new action with the noise `η`.
How many steps does it take until the start is forgotten?

* **Fast.** Let the influence of all other players on each player be at most `c * η` with `c < 1`,
  and let each player be drawn with a probability of at least `ν`. Then the influence of the start
  is multiplied by at most `1 - ν * (1 - c)` in each step
  (`HasInfluence.abs_logitLaw_sub_le`). With `K` players who are drawn with the same probability,
  `K / (1 - c) * log (K / ε)` steps are enough (`HasInfluence.abs_sum_logitLaw_sub_le`). This holds
  for each finite game. In particular, there is only one stationary law.
* **Slow.** In a game with an exact potential `Φ`, start at the profile `σ`. At each time, the
  profile `τ` has a probability of at most `exp ((Φ τ - Φ σ) / η)`
  (`IsExactPotential.logitLaw_single_le`). So a passage through profiles with a low potential takes
  a long time (`IsExactPotential.sum_logitLaw_single_le`).
* **Never faster.** In each game, a player who was not drawn still uses the first action
  (`le_sum_logitLaw_single`). So `K` players need at least about `K * log (1 / ε)` steps until
  only a share of `ε` still uses the first action.

## References

* `[LT11]`, §5.4, Proposition 152, treats the time for games with a potential. The statements and
  proofs here are different.
-/

namespace GameTheoryLib.StrategicGame

public section

open Convexity Filter MathlibExtras

variable {N : Type*} [DecidableEq N] {G : StrategicGame N ℝ}

/-- The number `L i j` bounds the **influence** of player `j` on player `i`: if `j` changes the
action, then the difference of the payoffs of two actions of `i` changes by at most `L i j`. -/
@[expose]
def HasInfluence (G : StrategicGame N ℝ) (L : N → N → ℝ) : Prop :=
  ∀ i j, j ≠ i → ∀ (σ : G.Profile) (b : G.strategy j) (a a' : G.strategy i),
    (G.payoff (deviate (deviate σ j b) i a) i - G.payoff (deviate σ i a) i) -
      (G.payoff (deviate (deviate σ j b) i a') i - G.payoff (deviate σ i a') i) ≤ L i j

private theorem deviate_deviate (σ : G.Profile) (i : N) (a b : G.strategy i) :
    deviate (deviate σ i a) i b = deviate σ i b :=
  Function.update_idem a b σ

variable [∀ i, Fintype (G.strategy i)] [∀ i, Nonempty (G.strategy i)] {η : ℝ}
  {m : StdSimplex ℝ N} {L : N → N → ℝ} {c ν : ℝ}

variable [Fintype N]

/-- One step makes the influence of each coordinate on the average of `f` smaller. -/
private theorem step_sub_le (hL : G.HasInfluence L) (hη : 0 < η) {f : G.Profile → ℝ} {d : N → ℝ}
    (hf : ∀ σ j b, f (deviate σ j b) - f σ ≤ d j) (σ : G.Profile) (j : N) (b : G.strategy j) :
    (G.logitStep η m (deviate σ j b)).iConvexComb f - (G.logitStep η m σ).iConvexComb f ≤
      ∑ i ∈ Finset.univ.erase j, m.weights i * (d j + L i j / η * d i) := by
  rw [iConvexComb_logitStep, iConvexComb_logitStep, iConvexComb_eq_univ_sum,
    iConvexComb_eq_univ_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_erase_add _ _ (Finset.mem_univ j)]
  simp only [deviate_deviate, sub_self, add_zero]
  refine Finset.sum_le_sum fun i hi => ?_
  have hji : j ≠ i := (Finset.ne_of_mem_erase hi).symm
  rw [← mul_sub]
  refine mul_le_mul_of_nonneg_left ?_ (m.weights_nonneg i)
  set p := gibbs η fun a => G.payoff (deviate (deviate σ j b) i a) i
  set q := gibbs η fun a => G.payoff (deviate σ i a) i
  have h₁ : p.iConvexComb (fun a => f (deviate (deviate σ j b) i a)) -
      q.iConvexComb (fun a => f (deviate (deviate σ j b) i a)) ≤ L i j / η * d i :=
    iConvexComb_gibbs_sub_le hη (hL i j hji σ b) fun a a' => by
      simpa only [deviate_deviate] using hf (deviate (deviate σ j b) i a') i a
  have h₂ : q.iConvexComb (fun a => f (deviate (deviate σ j b) i a)) ≤
      q.iConvexComb (fun a => f (deviate σ i a)) + d j :=
    iConvexComb_le_add q fun a _ => by
      have : deviate (deviate σ j b) i a = deviate (deviate σ i a) j b :=
        Function.update_comm hji b a σ
      rw [this]
      linarith [hf (deviate σ i a) j b]
  linarith

omit [∀ i, Fintype (G.strategy i)] [∀ i, Nonempty (G.strategy i)] in
/-- Change the coordinates one after the other. -/
private theorem sub_le_sum {f : G.Profile → ℝ} {d : N → ℝ}
    (hf : ∀ σ j b, f (deviate σ j b) - f σ ≤ d j) (σ τ : G.Profile) : f τ - f σ ≤ ∑ j, d j := by
  have h (s : Finset N) : f (s.piecewise τ σ) - f σ ≤ ∑ j ∈ s, d j := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert j t hj ih =>
      rw [Finset.piecewise_insert, Finset.sum_insert hj]
      linarith [hf (t.piecewise τ σ) j (τ j)]
  simpa using h Finset.univ

/-- After `n` steps, the influences of the coordinates of the start have a small sum. -/
private theorem exists_influence (hL : G.HasInfluence L) (hη : 0 < η)
    (hc : ∀ i, ∑ j ∈ Finset.univ.erase i, L i j ≤ c * η) (hc₁ : c ≤ 1)
    (hν : ∀ i, ν ≤ m.weights i) {f : G.Profile → ℝ} {d : N → ℝ} (hd : ∀ j, 0 ≤ d j)
    (hf : ∀ σ j b, f (deviate σ j b) - f σ ≤ d j) (hL₀ : ∀ i j, 0 ≤ L i j)
    (hρ : 0 ≤ 1 - ν * (1 - c)) (n : ℕ) :
    ∃ d' : N → ℝ, (∀ j, 0 ≤ d' j) ∧ ∑ j, d' j ≤ (1 - ν * (1 - c)) ^ n * ∑ j, d j ∧
      ∀ σ j b, ((fun g : G.Profile → ℝ => fun σ => (G.logitStep η m σ).iConvexComb g)^[n] f)
        (deviate σ j b) -
        ((fun g : G.Profile → ℝ => fun σ => (G.logitStep η m σ).iConvexComb g)^[n] f) σ ≤
          d' j := by
  induction n with
  | zero => exact ⟨d, hd, by simp, hf⟩
  | succ n ih =>
    obtain ⟨e, he₀, he, h⟩ := ih
    refine ⟨fun j => ∑ i ∈ Finset.univ.erase j, m.weights i * (e j + L i j / η * e i),
      fun j => Finset.sum_nonneg fun i _ => mul_nonneg (m.weights_nonneg i)
        (add_nonneg (he₀ j) (mul_nonneg (div_nonneg (hL₀ i j) hη.le) (he₀ i))), ?_, ?_⟩
    · rw [pow_succ', mul_assoc]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left he hρ)
      have h₁ : ∑ j, ∑ i ∈ Finset.univ.erase j, m.weights i * (e j + L i j / η * e i) =
          ∑ j, (1 - m.weights j) * e j +
            ∑ i, m.weights i * e i * ((∑ j ∈ Finset.univ.erase i, L i j) / η) := by
        simp only [mul_add, Finset.sum_add_distrib]
        congr 1
        · refine Finset.sum_congr rfl fun j _ => ?_
          rw [← Finset.sum_mul, ← m.total_of_fintype,
            ← Finset.sum_erase_add _ _ (Finset.mem_univ j), add_sub_cancel_right]
        · simp only [Finset.sum_div, Finset.mul_sum]
          rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun i => Finset.univ.erase i)
            (by simp [ne_comm])]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [h₁, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      have h₂ : (∑ j ∈ Finset.univ.erase i, L i j) / η ≤ c := by
        rw [div_le_iff₀ hη]
        exact hc i
      have h₃ := mul_le_mul_of_nonneg_left h₂ (mul_nonneg (m.weights_nonneg i) (he₀ i))
      have h₄ := mul_le_mul_of_nonneg_right (hν i) (mul_nonneg (sub_nonneg.2 hc₁) (he₀ i))
      linarith
    · intro σ j b
      rw [Function.iterate_succ_apply']
      exact step_sub_le hL hη h σ j b

omit [Fintype N] in
private theorem iConvexComb_logitLaw (p : StdSimplex ℝ G.Profile) (f : G.Profile → ℝ) (n : ℕ) :
    (G.logitLaw η m p n).iConvexComb f = p.iConvexComb
      ((fun g : G.Profile → ℝ => fun σ => (G.logitStep η m σ).iConvexComb g)^[n] f) := by
  induction n generalizing f with
  | zero => rw [logitLaw_zero, Function.iterate_zero_apply]
  | succ n ih => rw [logitLaw_succ, ← iConvexComb_assoc, ih, Function.iterate_succ_apply]

/-- **The start is forgotten fast.** Let the other players together have an influence of at most
`c * η` on each player, with `c ≤ 1`, and let each player be drawn with a probability of at least
`ν`. Let `f` change by at most `d j` if player `j` changes the action. Then the averages of `f`
after `n` steps from two starts differ by at most `(1 - ν * (1 - c)) ^ n * ∑ j, d j`. -/
theorem HasInfluence.abs_logitLaw_sub_le (hL : G.HasInfluence L) (hη : 0 < η)
    (hc : ∀ i, ∑ j ∈ Finset.univ.erase i, L i j ≤ c * η) (hc₁ : c ≤ 1)
    (hν : ∀ i, ν ≤ m.weights i) {f : G.Profile → ℝ} {d : N → ℝ}
    (hf : ∀ σ j b, f (deviate σ j b) - f σ ≤ d j) (p q : StdSimplex ℝ G.Profile) (n : ℕ) :
    |(G.logitLaw η m p n).iConvexComb f - (G.logitLaw η m q n).iConvexComb f| ≤
      (1 - ν * (1 - c)) ^ n * ∑ j, d j := by
  classical
  obtain ⟨σ₀⟩ : Nonempty G.Profile := inferInstance
  have hd (j : N) : 0 ≤ d j := by simpa using hf σ₀ j (σ₀ j)
  have hL₀ (i j : N) (hij : j ≠ i) : 0 ≤ L i j := by
    simpa using hL i j hij σ₀ (σ₀ j) (σ₀ i) (σ₀ i)
  obtain ⟨i₀⟩ : Nonempty N := by
    by_contra h
    rw [not_nonempty_iff] at h
    simpa using m.total_of_fintype
  have hc₀ : 0 ≤ c := by
    have h := (Finset.sum_nonneg fun j hj => hL₀ i₀ j (Finset.ne_of_mem_erase hj)).trans (hc i₀)
    exact nonneg_of_mul_nonneg_left h hη
  have hm : m.weights i₀ ≤ 1 := by
    rw [← m.total_of_fintype]
    exact Finset.single_le_sum (fun i _ => m.weights_nonneg i) (Finset.mem_univ i₀)
  have hρ : 0 ≤ 1 - ν * (1 - c) := by
    have h₁ := mul_le_mul_of_nonneg_right ((hν i₀).trans hm) (sub_nonneg.2 hc₁)
    linarith
  -- The numbers `L i i` do not matter.
  let L' (i j : N) : ℝ := if j = i then 0 else L i j
  have hL' : G.HasInfluence L' := fun i j hij σ b a a' => by
    simpa only [L', ite_eq_right hij] using hL i j hij σ b a a'
  have hc' (i : N) : ∑ j ∈ Finset.univ.erase i, L' i j ≤ c * η := by
    rw [Finset.sum_congr rfl fun j hj => ite_eq_right (Finset.ne_of_mem_erase hj)]
    exact hc i
  have hL₀' (i j : N) : 0 ≤ L' i j := by
    by_cases h : j = i
    · simp [L', h]
    · simpa [L', h] using hL₀ i j h
  obtain ⟨e, -, he, h⟩ := exists_influence hL' hη hc' hc₁ hν hd hf hL₀' hρ n
  rw [iConvexComb_logitLaw, iConvexComb_logitLaw]
  set g := (fun g : G.Profile → ℝ => fun σ => (G.logitStep η m σ).iConvexComb g)^[n] f
  have key (p q : StdSimplex ℝ G.Profile) : p.iConvexComb g - q.iConvexComb g ≤ ∑ j, e j := by
    have h₁ (τ : G.Profile) : g τ ≤ q.iConvexComb g + ∑ j, e j := by
      have := iConvexComb_mono (p := q) (f := fun _ => g τ) (g := fun σ => g σ + ∑ j, e j)
        fun σ _ => by linarith [sub_le_sum h σ τ]
      rwa [iConvexComb_const, iConvexComb_add_const] at this
    have h₂ := iConvexComb_mono (p := p) fun τ _ => h₁ τ
    rw [iConvexComb_const] at h₂
    linarith
  exact (abs_sub_le_iff.2 ⟨key p q, key q p⟩).trans he

/-- **The number of steps.** All `K` players are drawn with the same probability, and the other
players have an influence of at most `c * η` on each player, with `c < 1`. After at least
`K / (1 - c) * log (K / ε)` steps, the probabilities of each set of profiles for two starts differ
by at most `ε`. -/
theorem HasInfluence.abs_sum_logitLaw_sub_le (hL : G.HasInfluence L) (hη : 0 < η)
    (hc : ∀ i, ∑ j ∈ Finset.univ.erase i, L i j ≤ c * η) (hc₁ : c < 1)
    (hm : ∀ i, m.weights i = 1 / Fintype.card N) {ε : ℝ} (hε : 0 < ε) {n : ℕ}
    (hn : Fintype.card N / (1 - c) * Real.log (Fintype.card N / ε) ≤ n)
    (p q : StdSimplex ℝ G.Profile) (s : Finset G.Profile) :
    |∑ σ ∈ s, (G.logitLaw η m p n).weights σ - ∑ σ ∈ s, (G.logitLaw η m q n).weights σ| ≤ ε := by
  classical
  have hN : Nonempty N := by
    by_contra h
    rw [not_nonempty_iff] at h
    simpa using m.total_of_fintype
  have hK : (0 : ℝ) < Fintype.card N := Nat.cast_pos.2 Fintype.card_pos
  have h1c : 0 < 1 - c := sub_pos.2 hc₁
  have hsum (r : StdSimplex ℝ G.Profile) :
      ∑ σ ∈ s, r.weights σ = r.iConvexComb fun σ => if σ ∈ s then 1 else 0 := by
    rw [iConvexComb_eq_univ_sum]
    simp
  have h := hL.abs_logitLaw_sub_le (m := m) (f := fun σ => if σ ∈ s then (1 : ℝ) else 0)
    (d := fun _ => 1) hη hc hc₁.le (fun i => (hm i).ge)
    (fun σ j b => by split_ifs <;> norm_num) p q n
  rw [hsum, hsum]
  refine h.trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  set x : ℝ := 1 / Fintype.card N * (1 - c) with hx
  have hx₀ : 0 < x := by positivity
  have h₁ : (1 - x) ^ n ≤ Real.exp (-(n * x)) := by
    by_cases h' : 0 ≤ 1 - x
    · rw [← mul_neg, Real.exp_nat_mul]
      exact pow_le_pow_left₀ h' (by linarith [Real.add_one_le_exp (-x)]) n
    · -- This case is impossible, since `x ≤ 1`.
      refine absurd ?_ h'
      have h₀ : 0 ≤ c := by
        obtain ⟨i⟩ := hN
        obtain ⟨σ₀⟩ : Nonempty G.Profile := inferInstance
        have h := (Finset.sum_nonneg fun j hj => by
          simpa using hL i j (Finset.ne_of_mem_erase hj) σ₀ (σ₀ j) (σ₀ i) (σ₀ i)).trans (hc i)
        exact nonneg_of_mul_nonneg_left h hη
      have h₁ : (1 : ℝ) / Fintype.card N ≤ 1 := by
        rw [div_le_one hK]
        exact_mod_cast Fintype.card_pos (α := N)
      have h₂ : x ≤ 1 := (mul_le_of_le_one_left h1c.le h₁).trans (by linarith)
      linarith
  have h₂ : Real.log (Fintype.card N / ε) ≤ n * x := by
    calc Real.log (Fintype.card N / ε)
        = (Fintype.card N / (1 - c) * Real.log (Fintype.card N / ε)) * x := by
          rw [hx]
          field_simp
      _ ≤ n * x := mul_le_mul_of_nonneg_right hn hx₀.le
  calc (1 - x) ^ n * (Fintype.card N : ℝ)
      ≤ Real.exp (-Real.log (Fintype.card N / ε)) * Fintype.card N := by
        refine mul_le_mul_of_nonneg_right (h₁.trans ?_) hK.le
        exact Real.exp_le_exp.2 (neg_le_neg h₂)
    _ = ε := by
        rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
        field_simp

/-- **There is only one stationary law** if the influence of the others is small. This holds for
each finite game, also without a potential. -/
theorem HasInfluence.existsUnique_iConvexComb_logitStep (hL : G.HasInfluence L) (hη : 0 < η)
    (hc : ∀ i, ∑ j ∈ Finset.univ.erase i, L i j ≤ c * η) (hc₁ : c < 1)
    (hm : ∀ i, m.weights i = 1 / Fintype.card N) :
    ∃! q : StdSimplex ℝ G.Profile, q.iConvexComb (G.logitStep η m) = q := by
  classical
  obtain ⟨q, hq⟩ := exists_iConvexComb_eq_self (G.logitStep η m)
  refine ⟨q, hq, fun p hp => StdSimplex.weights_inj.1 (Finsupp.ext fun σ => ?_)⟩
  refine eq_of_abs_sub_nonpos (le_of_forall_pos_le_add fun ε hε => ?_)
  obtain ⟨n, hn⟩ := exists_nat_ge (Fintype.card N / (1 - c) * Real.log (Fintype.card N / ε))
  have h := hL.abs_sum_logitLaw_sub_le hη hc hc₁ hm hε hn p q {σ}
  rwa [logitLaw_eq_self hp, logitLaw_eq_self hq, Finset.sum_singleton, Finset.sum_singleton,
    ← zero_add ε] at h

/-- **The time until the play follows the Gibbs law** of an exact potential `Φ`, with `K` players
who are drawn with the same probability. After at least `K / (1 - c) * log (K / ε)` steps, the
probability of each set of profiles is at most `ε` away from its probability in the Gibbs law. -/
theorem IsExactPotential.abs_sum_logitLaw_sub_gibbs_le {Φ : G.Profile → ℝ}
    (hΦ : G.IsExactPotential Φ) (hL : G.HasInfluence L) (hη : 0 < η)
    (hc : ∀ i, ∑ j ∈ Finset.univ.erase i, L i j ≤ c * η) (hc₁ : c < 1)
    (hm : ∀ i, m.weights i = 1 / Fintype.card N) {ε : ℝ} (hε : 0 < ε) {n : ℕ}
    (hn : Fintype.card N / (1 - c) * Real.log (Fintype.card N / ε) ≤ n)
    (p : StdSimplex ℝ G.Profile) (s : Finset G.Profile) :
    |∑ σ ∈ s, (G.logitLaw η m p n).weights σ - ∑ σ ∈ s, (gibbs η Φ).weights σ| ≤ ε := by
  have h := hL.abs_sum_logitLaw_sub_le hη hc hc₁ hm hε hn p (gibbs η Φ) s
  rwa [logitLaw_eq_self (hΦ.gibbs_iConvexComb_logitStep η m)] at h

/-- **A player who is not drawn does not change.** After `n` steps, player `i` still uses the first
action with a probability of at least `(1 - m i) ^ n`. This holds for each finite game and each
noise. -/
theorem le_sum_logitLaw_single (η : ℝ) (m : StdSimplex ℝ N) (σ₀ : G.Profile) (i : N) (n : ℕ)
    [DecidableEq (G.strategy i)] : (1 - m.weights i) ^ n ≤
      ∑ σ with σ i = σ₀ i, (G.logitLaw η m (StdSimplex.single σ₀) n).weights σ := by
  classical
  let f (σ : G.Profile) : ℝ := if σ i = σ₀ i then 1 else 0
  have hf (σ : G.Profile) : 0 ≤ f σ := by simp only [f]; split_ifs <;> norm_num
  have hm : m.weights i ≤ 1 := m.weights_apply_le_one i
  have hstep (σ : G.Profile) : (1 - m.weights i) * f σ ≤ (G.logitStep η m σ).iConvexComb f := by
    rw [iConvexComb_logitStep, iConvexComb_eq_univ_sum,
      ← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    have h₁ : ∑ j ∈ Finset.univ.erase i, m.weights j *
        ((gibbs η fun a => G.payoff (deviate σ j a) j).iConvexComb fun a => f (deviate σ j a)) =
          (1 - m.weights i) * f σ := by
      rw [← m.total_of_fintype, ← Finset.sum_erase_add _ _ (Finset.mem_univ i),
        add_sub_cancel_right, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj => ?_
      simp only [f, deviate_of_ne σ _ (Finset.ne_of_mem_erase hj).symm, iConvexComb_const]
    rw [h₁]
    refine le_add_of_nonneg_right (mul_nonneg (m.weights_nonneg i) ?_)
    rw [iConvexComb_eq_univ_sum]
    exact Finset.sum_nonneg fun a _ => mul_nonneg ((gibbs η _).weights_nonneg a) (hf _)
  have key : (1 - m.weights i) ^ n ≤
      (G.logitLaw η m (StdSimplex.single σ₀) n).iConvexComb f := by
    induction n with
    | zero => simp [f]
    | succ n ih =>
      rw [logitLaw_succ, ← iConvexComb_assoc, pow_succ']
      refine (mul_le_mul_of_nonneg_left ih (sub_nonneg.2 hm)).trans ?_
      rw [← iConvexComb_const_mul]
      exact iConvexComb_mono fun σ _ => hstep σ
  refine key.trans (le_of_eq ?_)
  rw [iConvexComb_eq_univ_sum, Finset.sum_filter]
  simp [f]

private theorem single_le_gibbs (Φ : G.Profile → ℝ) (σ τ : G.Profile) :
    (StdSimplex.single σ : StdSimplex ℝ G.Profile).weights τ ≤
      ((gibbs η Φ).weights σ)⁻¹ * (gibbs η Φ).weights τ := by
  classical
  have h := gibbs_weights_pos η Φ σ
  by_cases hτ : τ = σ
  · rw [hτ, inv_mul_cancel₀ h.ne']
    simp
  · rw [StdSimplex.weights_single, Finsupp.single_apply, ite_eq_right (Ne.symm hτ)]
    exact mul_nonneg (inv_nonneg.2 h.le) ((gibbs η Φ).weights_nonneg τ)

private theorem inv_gibbs_mul (Φ : G.Profile → ℝ) (σ τ : G.Profile) :
    ((gibbs η Φ).weights σ)⁻¹ * (gibbs η Φ).weights τ = Real.exp ((Φ τ - Φ σ) / η) := by
  have hZ : 0 < ∑ b, Real.exp (Φ b / η) :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  rw [gibbs_weights_eq, gibbs_weights_eq, sub_div, Real.exp_sub]
  field_simp

omit [Fintype N] in
/-- **Profiles with a low potential are rare at each time.** Start at the profile `σ`. After `n`
steps, the profile `τ` has a probability of at most `exp ((Φ τ - Φ σ) / η)`. -/
theorem IsExactPotential.logitLaw_single_le [Finite N] {Φ : G.Profile → ℝ}
    (hΦ : G.IsExactPotential Φ) (η : ℝ) (m : StdSimplex ℝ N) (σ τ : G.Profile) (n : ℕ) :
    (G.logitLaw η m (StdSimplex.single σ) n).weights τ ≤ Real.exp ((Φ τ - Φ σ) / η) := by
  classical
  let := Fintype.ofFinite N
  rw [← inv_gibbs_mul, logitLaw_eq_iterate]
  exact weights_iterate_le_mul (hΦ.gibbs_iConvexComb_logitStep η m) (single_le_gibbs Φ σ) n τ

omit [Fintype N] in
/-- **A passage with a low potential takes a long time.** Start at the profile `σ`, which is not in
the set `B`. Let `D` contain all profiles outside of `B` from which one player can lead the play to
`B`. Then after `n` steps, the probability of `B` is at most `n` times the sum of
`exp ((Φ τ - Φ σ) / η)` over `D`. -/
theorem IsExactPotential.sum_logitLaw_single_le [Finite N] {Φ : G.Profile → ℝ}
    (hΦ : G.IsExactPotential Φ) (η : ℝ) (m : StdSimplex ℝ N) {σ : G.Profile}
    {B D : Finset G.Profile} (hσ : σ ∉ B)
    (hB : ∀ τ, τ ∉ B → τ ∉ D → ∀ i a, deviate τ i a ∉ B) (n : ℕ) :
    ∑ τ ∈ B, (G.logitLaw η m (StdSimplex.single σ) n).weights τ ≤
      n * ∑ τ ∈ D, Real.exp ((Φ τ - Φ σ) / η) := by
  classical
  let := Fintype.ofFinite N
  have h := sum_weights_iterate_le (B := B) (D := D) (hΦ.gibbs_iConvexComb_logitStep η m)
    (single_le_gibbs Φ σ) (fun τ h₁ h₂ ρ hρ => ?_) n
  · have h₀ : ∑ τ ∈ B, (StdSimplex.single σ : StdSimplex ℝ G.Profile).weights τ = 0 :=
      Finset.sum_eq_zero fun τ hτ => by
        rw [StdSimplex.weights_single, Finsupp.single_apply, ite_eq_right]
        rintro rfl
        exact hσ hτ
    rw [h₀, zero_add, Finset.mul_sum] at h
    simpa only [inv_gibbs_mul, logitLaw_eq_iterate] using h
  · rw [logitStep_weights, iConvexComb_eq_univ_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [ite_eq_right, mul_zero]
    intro heq
    exact hB τ h₁ h₂ i (ρ i) (by rwa [heq])

end

end GameTheoryLib.StrategicGame
