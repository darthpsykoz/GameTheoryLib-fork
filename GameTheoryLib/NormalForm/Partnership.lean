module

public import GameTheoryLib.NormalForm.Constrained
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.Linarith

/-!
# Partners who share the output

Partners choose efforts, and the efforts determine the probabilities of the outputs. The partners
see only the output, and they share it. Is there a way to share so that efficient efforts are an
equilibrium?

- Let the efforts matter only through one number, for example their sum. If all shares together are
  the whole output, then efficient efforts cannot be an equilibrium, unless more effort costs
  nothing at the margin.
- If more effort makes high outputs more likely, then the shares cannot all increase with the
  output.
-/

namespace GameTheoryLib

public section

/-- Partners `N` with efforts in the real numbers. The outputs have the labels `S`. -/
structure Partnership (N S : Type*) where
  /-- The possible efforts of each partner. -/
  efforts : N → Set ℝ
  /-- The value of each output. -/
  output : S → ℝ
  /-- The probabilities of the outputs for each profile of efforts. -/
  law : (N → ℝ) → S → ℝ
  /-- The cost of the effort for each partner. -/
  cost : N → ℝ → ℝ

namespace Partnership

variable {N S : Type*} [Fintype S] (P : Partnership N S)

/-- The game in which partner `i` gets the payment `share i s` for the output `s`. -/
@[expose]
def game (share : N → S → ℝ) : ConstrainedGame N (fun _ => ℝ) ℝ where
  actions := P.efforts
  payoff a i := ∑ s, P.law a s * share i s - P.cost i (a i)

/-- The partners share the whole output, and nothing more. -/
@[expose]
def IsBalanced [Fintype N] (share : N → S → ℝ) : Prop := ∀ s, ∑ i, share i s = P.output s

/-- The expected output minus all costs. -/
@[expose]
def welfare [Fintype N] (a : N → ℝ) : ℝ := ∑ s, P.law a s * P.output s - ∑ i, P.cost i (a i)

/-- No other possible efforts give a larger welfare. -/
@[expose]
def IsEfficient [Fintype N] (a : (i : N) → P.efforts i) : Prop :=
  ∀ b : (i : N) → P.efforts i, P.welfare (fun i => b i) ≤ P.welfare fun i => a i

variable {P} [DecidableEq N] {share : N → S → ℝ} {a : (i : N) → P.efforts i} {i : N}
  {d : S → ℝ} {c : ℝ}

omit [Fintype S] in
private theorem update_val (a : (i : N) → P.efforts i) (i : N) (x : P.efforts i) :
    (fun j => (Function.update a i x j : ℝ)) = Function.update (fun j => (a j : ℝ)) i x := by
  funext j
  by_cases h : j = i
  · subst h
    simp
  · simp [Function.update_of_ne h]

/-- The payoff of a partner who changes only the own effort. -/
theorem payoff_deviate (share : N → S → ℝ) (a : (i : N) → P.efforts i) (i : N) (x : P.efforts i) :
    (P.game share).toStrategicGame.payoff
        (StrategicGame.deviate (G := (P.game share).toStrategicGame) a i x) i =
      ∑ s, P.law (Function.update (fun j => (a j : ℝ)) i x) s * share i s - P.cost i x := by
  change ∑ s, P.law (fun j => (Function.update a i x j : ℝ)) s * share i s -
    P.cost i (Function.update a i x i : ℝ) = _
  rw [update_val, Function.update_self]

/-- In an equilibrium, the marginal payment of each partner is the marginal cost. Here `d s` is the
derivative of the probability of `s` in the effort of the partner, and `c` is the marginal cost. -/
theorem sum_share_eq_of_isNashEquilibrium
    (h : (P.game share).toStrategicGame.IsNashEquilibrium a) (hi : P.efforts i ∈ nhds (a i : ℝ))
    (hd : ∀ s, HasDerivAt (fun x => P.law (Function.update (fun j => (a j : ℝ)) i x) s) (d s) (a i))
    (hc : HasDerivAt (P.cost i) c (a i)) : ∑ s, d s * share i s = c := by
  have hmax : IsLocalMax (fun x =>
      ∑ s, P.law (Function.update (fun j => (a j : ℝ)) i x) s * share i s - P.cost i x) (a i) := by
    filter_upwards [hi] with x hx
    have := h i ⟨x, hx⟩
    simp only [Function.update_eq_self]
    exact (payoff_deviate share a i ⟨x, hx⟩).symm.trans_le this
  exact sub_eq_zero.1 (hmax.hasDerivAt_eq_zero
    ((HasDerivAt.fun_sum fun s _ => (hd s).mul_const (share i s)).sub hc))

/-- For efficient efforts, the marginal output is the marginal cost. -/
theorem IsEfficient.sum_output_eq [Fintype N] (h : P.IsEfficient a)
    (hi : P.efforts i ∈ nhds (a i : ℝ))
    (hd : ∀ s, HasDerivAt (fun x => P.law (Function.update (fun j => (a j : ℝ)) i x) s) (d s) (a i))
    (hc : HasDerivAt (P.cost i) c (a i)) : ∑ s, d s * P.output s = c := by
  have hmax : IsLocalMax (fun x =>
      ∑ s, P.law (Function.update (fun j => (a j : ℝ)) i x) s * P.output s - P.cost i x) (a i) := by
    filter_upwards [hi] with x hx
    have := h (Function.update a i ⟨x, hx⟩)
    rw [update_val] at this
    simp only [welfare] at this
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ (fun j => P.cost j (a j)) (Finset.mem_univ i),
      Finset.sum_congr (s₁ := Finset.univ.erase i)
        (f := fun j => P.cost j (Function.update (fun j => (a j : ℝ)) i x j)) rfl fun j hj => by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]] at this
    simp only [Function.update_self, Function.update_eq_self] at this ⊢
    linarith
  exact sub_eq_zero.1 (hmax.hasDerivAt_eq_zero
    ((HasDerivAt.fun_sum fun s _ => (hd s).mul_const (P.output s)).sub hc))

/-- **Balanced shares and efficient efforts.** Let the efforts matter only through the number `θ`,
and let each effort change this number at the margin. If efficient efforts are an equilibrium for
balanced shares, then the marginal costs of all efforts are zero. So if more effort is costly for
some partner, then there are no such shares.

Reference: Dutta & Radner, *Moral Hazard*, in *Handbook of Game Theory* 2 (1994),
Proposition 5.1. -/
theorem IsEfficient.marginal_cost_eq_zero [Fintype N] [Nontrivial N] (h : P.IsEfficient a)
    (hn : (P.game share).toStrategicGame.IsNashEquilibrium a) (hb : P.IsBalanced share)
    (hi : ∀ i, P.efforts i ∈ nhds (a i : ℝ)) {θ : (N → ℝ) → ℝ} {ψ : S → ℝ → ℝ}
    (hlaw : ∀ b s, P.law b s = ψ s (θ b)) {ψ' : S → ℝ}
    (hψ : ∀ s, HasDerivAt (ψ s) (ψ' s) (θ fun j => a j)) {t : N → ℝ} (ht : ∀ i, t i ≠ 0)
    (hθ : ∀ i, HasDerivAt (fun x => θ (Function.update (fun j => (a j : ℝ)) i x)) (t i) (a i))
    {c : N → ℝ} (hc : ∀ i, HasDerivAt (P.cost i) (c i) (a i)) (i : N) : c i = 0 := by
  have hd (i : N) (s : S) : HasDerivAt
      (fun x => P.law (Function.update (fun j => (a j : ℝ)) i x) s) (ψ' s * t i) (a i) := by
    simp only [hlaw]
    refine HasDerivAt.comp (a i : ℝ) (h₂ := ψ s) ?_ (hθ i)
    simpa only [Function.update_eq_self] using hψ s
  have hout (i : N) : (∑ s, ψ' s * P.output s) * t i = c i := by
    rw [← h.sum_output_eq (hi i) (hd i) (hc i), Finset.sum_mul]
    exact Finset.sum_congr rfl fun s _ => by ring
  have hshare (i : N) : (∑ s, ψ' s * share i s) * t i = c i := by
    rw [← sum_share_eq_of_isNashEquilibrium hn (hi i) (hd i) (hc i), Finset.sum_mul]
    exact Finset.sum_congr rfl fun s _ => by ring
  have hsum : ∑ i, ∑ s, ψ' s * share i s = ∑ s, ψ' s * P.output s := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun s _ => by rw [← Finset.mul_sum, hb s]
  simp only [fun i => mul_right_cancel₀ (ht i) ((hshare i).trans (hout i).symm), Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul] at hsum
  have hcard : (1 : ℝ) < Fintype.card N := by exact_mod_cast Fintype.one_lt_card
  have h₀ : ∑ s, ψ' s * P.output s = 0 := by
    have : ((Fintype.card N : ℝ) - 1) * ∑ s, ψ' s * P.output s = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left (sub_pos.2 hcard).ne'
  rw [← hout i, h₀, zero_mul]

/-- **Not all shares increase with the output.** Let more effort of each partner make high outputs
more likely: it increases the average of each function that increases with the output and is not
constant. If efficient efforts are an equilibrium for balanced shares, then the share of some
partner does not always increase with the output.

Reference: Dutta & Radner, *Moral Hazard*, in *Handbook of Game Theory* 2 (1994),
Proposition 5.3. -/
theorem IsEfficient.exists_not_monotone [Fintype N] [Nontrivial N] [LinearOrder S]
    (h : P.IsEfficient a) (hn : (P.game share).toStrategicGame.IsNashEquilibrium a)
    (hb : P.IsBalanced share) (hi : ∀ i, P.efforts i ∈ nhds (a i : ℝ)) {d : N → S → ℝ}
    (hd : ∀ i s, HasDerivAt (fun x => P.law (Function.update (fun j => (a j : ℝ)) i x) s) (d i s)
      (a i))
    (hdom : ∀ i (f : S → ℝ), Monotone f → (∃ s t, f s < f t) → 0 < ∑ s, d i s * f s)
    (hout : ∃ s t, P.output s ≠ P.output t) {c : N → ℝ}
    (hc : ∀ i, HasDerivAt (P.cost i) (c i) (a i)) : ∃ i, ¬ Monotone (share i) := by
  by_contra! hmono
  obtain ⟨k, s, t, hst⟩ : ∃ k s t, share k s < share k t := by
    by_contra! hle
    obtain ⟨s, t, hst⟩ := hout
    refine hst ?_
    rw [← hb, ← hb]
    exact Finset.sum_congr rfl fun k _ => (hle k t s).antisymm (hle k s t)
  obtain ⟨i, hik⟩ := exists_ne k
  -- The other partners also gain from the effort of partner `i`.
  have hpos := hdom i (fun s => ∑ j ∈ Finset.univ.erase i, share j s)
    (fun s t hst => Finset.sum_le_sum fun j _ => hmono j hst)
    ⟨s, t, Finset.sum_lt_sum (fun j _ => hmono j ((hmono k).reflect_lt hst).le)
      ⟨k, Finset.mem_erase.2 ⟨hik.symm, Finset.mem_univ _⟩, hst⟩⟩
  have h₁ := h.sum_output_eq (hi i) (hd i) (hc i)
  have h₂ := sum_share_eq_of_isNashEquilibrium hn (hi i) (hd i) (hc i)
  have : ∑ s, d i s * P.output s =
      ∑ s, d i s * share i s + ∑ s, d i s * ∑ j ∈ Finset.univ.erase i, share j s := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ => by
      rw [← mul_add, Finset.add_sum_erase _ (fun j => share j s) (Finset.mem_univ i), hb s]
  linarith

end Partnership

end

end GameTheoryLib
