module

public import GameTheoryLib.NormalForm.Partnership
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Shares that make efficient efforts an equilibrium

Partners choose efforts and share the output, as in `GameTheoryLib.NormalForm.Partnership`. If all
efforts have the same effect on the output, then no way to share the whole output works. Here the
efforts have different effects. For example, one partner makes a bad output less probable, and
another partner makes a very good output more probable. Then the output says something about who
worked.

- We can choose balanced shares with any marginal payments if and only if each effort has an effect,
  and two partners have different effects.
- If the probabilities are linear in the effort of each partner, then such shares make efficient
  efforts an equilibrium.
- For two partners and three outputs, this also holds without linear probabilities, under conditions
  on the ratios of the marginal probabilities.
-/

namespace GameTheoryLib

public section

namespace Partnership

variable {N S : Type*} [Fintype S]

section Equilibrium

variable [Fintype N] [DecidableEq N] {P : Partnership N S} {a : (i : N) → P.efforts i}

/-- Take efficient efforts. If each partner alone cannot reduce the expected payment to all the
others, then the efforts are an equilibrium. -/
theorem IsEfficient.isNashEquilibrium (h : P.IsEfficient a) {share : N → S → ℝ}
    (hle : ∀ i, ∀ x ∈ P.efforts i, ∑ s, P.law (fun j => a j) s * (P.output s - share i s) ≤
      ∑ s, P.law (Function.update (fun j => (a j : ℝ)) i x) s * (P.output s - share i s)) :
    (P.game share).toStrategicGame.IsNashEquilibrium a := by
  rintro i ⟨x, hx⟩
  have h1 := h (Function.update a i ⟨x, hx⟩)
  have hval : (fun j => (Function.update a i ⟨x, hx⟩ j : ℝ)) =
      Function.update (fun j => (a j : ℝ)) i x := by
    funext j
    by_cases hj : j = i
    · subst hj
      simp
    · simp [Function.update_of_ne hj]
  rw [hval] at h1
  simp only [welfare] at h1
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ (fun j => P.cost j (a j)) (Finset.mem_univ i),
    Finset.sum_congr (s₁ := Finset.univ.erase i)
      (f := fun j => P.cost j (Function.update (fun j => (a j : ℝ)) i x j)) rfl fun j hj => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]] at h1
  have h2 := hle i x hx
  have h3 := payoff_deviate share a i ⟨x, hx⟩
  have h4 : (P.game share).toStrategicGame.payoff a i =
      ∑ s, P.law (fun j => a j) s * share i s - P.cost i (a i) := rfl
  refine h3.trans_le (le_of_le_of_eq ?_ h4.symm)
  simp only [mul_sub, Finset.sum_sub_distrib, Function.update_self] at h1 h2 ⊢
  linarith

end Equilibrium

section Marginal

variable {d : N → S → ℝ}

/-- The efforts of two partners have different effects. Here `d i s` is the marginal effect of the
effort of partner `i` on the probability of the output `s`. For some partners `i` and `j`, the
effects are not multiples of each other. -/
@[expose]
def HaveDifferentEffects (d : N → S → ℝ) : Prop := ∃ i j s t, d i s * d j t ≠ d i t * d j s

/-- **Shares with given marginal payments.** Let two partners have different effects. Then the
partners can share the output `G` such that the marginal payment of each partner `i` is `c i`. This
number must be zero if the effort of the partner has no effect. -/
theorem HaveDifferentEffects.exists_share [Fintype N] (h : HaveDifferentEffects d) (G : S → ℝ)
    {c : N → ℝ} (hc : ∀ i, (∀ s, d i s = 0) → c i = 0) :
    ∃ share : N → S → ℝ, (∀ s, ∑ i, share i s = G s) ∧ ∀ i, ∑ s, d i s * share i s = c i := by
  classical
  obtain ⟨p, q, s, t, hst⟩ := h
  have hpq : p ≠ q := by
    rintro rfl
    exact hst (mul_comm _ _)
  -- Each partner alone can get the right marginal payment.
  have hone (i : N) : ∃ v : S → ℝ, ∑ s, d i s * v s = c i := by
    by_cases hi : ∀ s, d i s = 0
    · exact ⟨0, by simp [hc i hi]⟩
    · push Not at hi
      obtain ⟨s, hs⟩ := hi
      exact ⟨Pi.single s (c i / d i s), by simp [Pi.single_apply, mul_div_cancel₀ _ hs]⟩
  choose v hv using hone
  -- The payments for two outputs solve two equations.
  have htwo (α β : ℝ) : ∃ x : S → ℝ, ∑ s, d p s * x s = α ∧ ∑ s, d q s * x s = β := by
    have hD : d p s * d q t - d p t * d q s ≠ 0 := sub_ne_zero.2 hst
    refine ⟨Pi.single s ((α * d q t - β * d p t) / (d p s * d q t - d p t * d q s)) +
      Pi.single t ((β * d p s - α * d q s) / (d p s * d q t - d p t * d q s)), ?_, ?_⟩ <;>
    · simp only [Pi.add_apply, Pi.single_apply, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_eq_iff hD]
      ring
  let g : S → ℝ := fun s => G s - ∑ i ∈ (Finset.univ.erase p).erase q, v i s
  obtain ⟨x, hx1, hx2⟩ := htwo (c p) (∑ s, d q s * g s - c q)
  have hq : q ∈ Finset.univ.erase p := Finset.mem_erase.2 ⟨hpq.symm, Finset.mem_univ q⟩
  refine ⟨fun i => if i = p then x else if i = q then g - x else v i, fun s => ?_, fun i => ?_⟩
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p), ← Finset.add_sum_erase _ _ hq,
      Finset.sum_congr (s₁ := (Finset.univ.erase p).erase q) (g := fun i => v i s) rfl
        fun i hi => ?_]
    · simp only [ite_true, ite_eq_right hpq.symm, Pi.sub_apply, g]
      ring
    · simp only [Finset.mem_erase] at hi
      simp [hi.1, hi.2.1]
  · by_cases hip : i = p
    · subst hip
      simpa using hx1
    by_cases hiq : i = q
    · subst hiq
      simp only [ite_true, ite_eq_right hip, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, hx2]
      ring
    · simpa [hip, hiq] using hv i

/-- **When can the partners choose all marginal payments?** This is possible for each output and all
marginal payments if and only if each effort has an effect and two partners have different effects.
-/
theorem forall_exists_share_iff [Fintype N] [Nonempty S] :
    (∀ (G : S → ℝ) (c : N → ℝ), ∃ share : N → S → ℝ, (∀ s, ∑ i, share i s = G s) ∧
      ∀ i, ∑ s, d i s * share i s = c i) ↔ (∀ i, ∃ s, d i s ≠ 0) ∧ HaveDifferentEffects d := by
  classical
  refine ⟨fun h => ?_, fun h G c => h.2.exists_share G fun i hi => ?_⟩
  · have heffect (i : N) : ∃ s, d i s ≠ 0 := by
      by_contra! hi
      obtain ⟨share, -, hs⟩ := h 0 1
      simpa [hi] using hs i
    refine ⟨heffect, ?_⟩
    by_contra hsame
    simp only [HaveDifferentEffects, not_exists, not_not] at hsame
    obtain ⟨i⟩ : Nonempty N := by
      by_contra hN
      rw [not_nonempty_iff] at hN
      obtain ⟨share, hs, -⟩ := h 1 0
      simpa using hs (Classical.arbitrary S)
    obtain ⟨s, hs⟩ := heffect i
    obtain ⟨share, h1, h2⟩ := h (Pi.single s 1) 0
    -- All partners have the marginal payment zero for the effects of partner `i`.
    have h3 (j : N) : ∑ t, d i t * share j t = 0 := by
      have hj : d j s ≠ 0 := by
        intro hj
        obtain ⟨t, ht⟩ := heffect j
        have := hsame i j s t
        rw [hj, mul_zero] at this
        exact mul_ne_zero hs ht this
      refine (mul_eq_zero.1 ?_).resolve_left hj
      calc d j s * ∑ t, d i t * share j t = d i s * ∑ t, d j t * share j t := by
            rw [Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun t _ => by linear_combination -share j t * hsame i j s t
        _ = 0 := by rw [h2 j, Pi.zero_apply, mul_zero]
    have h4 : ∑ t, d i t * (Pi.single s 1 : S → ℝ) t = 0 := by
      simp only [← h1, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun j _ => h3 j
    simp [Pi.single_apply, hs] at h4
  · obtain ⟨s, hs⟩ := h.1 i
    exact absurd (hi s) hs

end Marginal

section Shares

variable [Fintype N] [DecidableEq N] {P : Partnership N S} {a : (i : N) → P.efforts i}

/-- **Shares that work.** Let the probabilities of the outputs be linear in the effort of each
partner, and let two partners have different effects. Then the partners can share the whole output
such that the efficient efforts are an equilibrium. The costs of the efforts can be any functions.

Compare this with `IsEfficient.marginal_cost_eq_zero`, where all efforts have the same effect.

Reference: Dutta & Radner, *Moral Hazard*, in *Handbook of Game Theory* 2 (1994),
Theorem 5.2(i), for the first-order conditions. -/
theorem IsEfficient.exists_isNashEquilibrium (h : P.IsEfficient a) {d : N → S → ℝ}
    (hlaw : ∀ i, ∀ x ∈ P.efforts i, ∀ s, P.law (Function.update (fun j => (a j : ℝ)) i x) s =
      P.law (fun j => a j) s + (x - a i) * d i s) (hd : HaveDifferentEffects d) :
    ∃ share, P.IsBalanced share ∧ (P.game share).toStrategicGame.IsNashEquilibrium a := by
  obtain ⟨share, hs, hc⟩ := hd.exists_share P.output (c := fun i => ∑ s, d i s * P.output s)
    fun i hi => by simp [hi]
  refine ⟨share, hs, h.isNashEquilibrium fun i x hx => le_of_eq ?_⟩
  have : ∑ s, d i s * (P.output s - share i s) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, hc i, sub_self]
  simp only [hlaw i x hx, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, this,
    mul_zero, add_zero]

end Shares

section TwoPartners

/-- A function on an interval is lowest at `a` if its derivative is not positive on the left and not
negative on the right. -/
private theorem le_of_deriv_sign {E : Set ℝ} (hE : Convex ℝ E) {f f' : ℝ → ℝ} {a x : ℝ}
    (hf : ContinuousOn f E) (hf' : ∀ y ∈ interior E, HasDerivAt f (f' y) y) (ha : a ∈ E)
    (hx : x ∈ E) (hleft : ∀ y ∈ interior E, y ≤ a → f' y ≤ 0)
    (hright : ∀ y ∈ interior E, a ≤ y → 0 ≤ f' y) : f a ≤ f x := by
  rcases le_total x a with h | h
  · have hsub : Set.Icc x a ⊆ E := hE.ordConnected.out hx ha
    have hint : interior (Set.Icc x a) ⊆ interior E := interior_mono hsub
    refine antitoneOn_of_deriv_nonpos (convex_Icc x a) (hf.mono hsub)
      (fun y hy => (hf' y (hint hy)).differentiableAt.differentiableWithinAt) (fun y hy => ?_)
      (Set.left_mem_Icc.2 h) (Set.right_mem_Icc.2 h) h
    rw [(hf' y (hint hy)).deriv]
    exact hleft y (hint hy) (interior_subset hy).2
  · have hsub : Set.Icc a x ⊆ E := hE.ordConnected.out ha hx
    have hint : interior (Set.Icc a x) ⊆ interior E := interior_mono hsub
    refine monotoneOn_of_deriv_nonneg (convex_Icc a x) (hf.mono hsub)
      (fun y hy => (hf' y (hint hy)).differentiableAt.differentiableWithinAt) (fun y hy => ?_)
      (Set.left_mem_Icc.2 h) (Set.right_mem_Icc.2 h) h
    rw [(hf' y (hint hy)).deriv]
    exact hright y (hint hy) (interior_subset hy).1

/-- **Two partners and three outputs.** The outputs `0`, `1` and `2` increase. Here `D i s x` is the
derivative of the probability of `s` in the effort `x` of partner `i`, if the other partner has the
efficient effort. More effort makes the output `0` less probable, and also the outputs `0` and `1`
together. Let the efficient efforts be in the interior.

At the efficient efforts, the ratio `D i 1 / D i 0` is lower for the first partner than for the
second one. This ratio increases with the effort of the first partner and decreases with the effort
of the second partner. Then the partners can share the whole output such that the efficient efforts
are an equilibrium. The payment `k` of the first partner for the best output can be any number.

Reference: Dutta & Radner, *Moral Hazard*, in *Handbook of Game Theory* 2 (1994),
Theorem 5.2(ii). -/
theorem IsEfficient.exists_isNashEquilibrium_of_ratio {P : Partnership (Fin 2) (Fin 3)}
    {a : (i : Fin 2) → P.efforts i} (h : P.IsEfficient a) (hsum : ∀ b, ∑ s, P.law b s = 1)
    (hout : Monotone P.output) (hconv : ∀ i, Convex ℝ (P.efforts i))
    (hint : ∀ i, (a i : ℝ) ∈ interior (P.efforts i)) {D : Fin 2 → Fin 3 → ℝ → ℝ}
    (hcont : ∀ i s, ContinuousOn (fun x => P.law (Function.update (fun j => (a j : ℝ)) i x) s)
      (P.efforts i))
    (hD : ∀ i s, ∀ x ∈ interior (P.efforts i),
      HasDerivAt (fun x => P.law (Function.update (fun j => (a j : ℝ)) i x) s) (D i s x) x)
    (hlow : ∀ i, ∀ x ∈ interior (P.efforts i), D i 0 x < 0)
    (hlow' : ∀ i, ∀ x ∈ interior (P.efforts i), D i 0 x + D i 1 x < 0)
    (hdet : D 0 1 (a 0) * D 1 0 (a 1) < D 0 0 (a 0) * D 1 1 (a 1))
    (hfst : MonotoneOn (fun x => D 0 1 x / D 0 0 x) (interior (P.efforts 0)))
    (hsnd : AntitoneOn (fun x => D 1 1 x / D 1 0 x) (interior (P.efforts 1))) (k : ℝ) :
    ∃ share, P.IsBalanced share ∧ share 0 2 = k ∧
      (P.game share).toStrategicGame.IsNashEquilibrium a := by
  let r (i : Fin 2) : ℝ := D i 1 (a i) / D i 0 (a i)
  have hr : r 0 < r 1 := by
    simp only [r]
    rw [← neg_div_neg_eq, ← neg_div_neg_eq (D 1 1 (a 1)), div_lt_div_iff₀
      (neg_pos.2 (hlow 0 _ (hint 0))) (neg_pos.2 (hlow 1 _ (hint 1)))]
    linarith
  have hr' (i : Fin 2) : -1 < r i := by
    have h1 := hlow i _ (hint i)
    have h2 := hlow' i _ (hint i)
    simp only [r]
    rw [lt_div_iff_of_neg h1]
    linarith
  have hG1 : P.output 0 ≤ P.output 1 := hout (by decide)
  have hG2 : P.output 1 ≤ P.output 2 := hout (by decide)
  -- The payments for the outputs `0` and `1`, compared to the output `2`.
  let g0 := P.output 0 - P.output 2
  let g1 := P.output 1 - P.output 2
  have hnum (i : Fin 2) : g0 + r i * g1 ≤ 0 := by
    have := hr' i
    simp only [g0, g1]
    nlinarith
  let u := (g0 + r 0 * g1) / (r 0 - r 1)
  let t := -(g0 + r 1 * g1) / (r 0 - r 1)
  have hu : 0 ≤ u := div_nonneg_of_nonpos (hnum 0) (by linarith)
  have ht : t ≤ 0 := div_nonpos_of_nonneg_of_nonpos (by linarith [hnum 1]) (by linarith)
  have hne : r 0 - r 1 ≠ 0 := by linarith
  have hut : u + t = g1 := by
    simp only [u, t]
    field_simp
    ring
  have hut' : -r 1 * u + -r 0 * t = g0 := by
    simp only [u, t]
    field_simp
    ring
  -- The expected payment of the partner `i` for the other one.
  have hmin (i : Fin 2) (w m : ℝ)
      (hw : ∀ x ∈ interior (P.efforts i), (x ≤ a i → w * D i 0 x * (D i 1 x / D i 0 x - r i) ≤ 0) ∧
        (a i ≤ x → 0 ≤ w * D i 0 x * (D i 1 x / D i 0 x - r i))) (S : Fin 3 → ℝ)
      (hS0 : S 0 = m - r i * w) (hS1 : S 1 = m + w) (hS2 : S 2 = m) :
      ∀ x ∈ P.efforts i, ∑ s, P.law (fun j => a j) s * S s ≤
        ∑ s, P.law (Function.update (fun j => (a j : ℝ)) i x) s * S s := by
    intro x hx
    have heq (b : Fin 2 → ℝ) :
        ∑ s, P.law b s * S s = m + w * (P.law b 1 - r i * P.law b 0) := by
      have := hsum b
      rw [Fin.sum_univ_three] at this ⊢
      rw [hS0, hS1, hS2]
      linear_combination m * this
    have := le_of_deriv_sign (hconv i)
      (f := fun x => m + w * (P.law (Function.update (fun j => (a j : ℝ)) i x) 1 -
        r i * P.law (Function.update (fun j => (a j : ℝ)) i x) 0))
      (f' := fun x => w * (D i 1 x - r i * D i 0 x)) (a := a i) (x := x)
      (continuousOn_const.add (continuousOn_const.mul
        ((hcont i 1).sub (continuousOn_const.mul (hcont i 0)))))
      (fun y hy => (((hD i 1 y hy).sub ((hD i 0 y hy).const_mul (r i))).const_mul w).const_add m)
      (a i).2 hx (fun y hy hya => ?_) fun y hy hya => ?_
    · simp only [Function.update_eq_self] at this
      rwa [heq, heq]
    all_goals
      have h0 := (hlow i y hy).ne
      have e : w * (D i 1 y - r i * D i 0 y) = w * D i 0 y * (D i 1 y / D i 0 y - r i) := by
        field_simp
      rw [e]
    · exact (hw y hy).1 hya
    · exact (hw y hy).2 hya
  refine ⟨![![k - r 1 * u, k + u, k], ![P.output 2 - k - r 0 * t, P.output 2 - k + t,
    P.output 2 - k]], fun s => ?_, rfl, h.isNashEquilibrium fun i => ?_⟩
  · rw [Fin.sum_univ_two]
    fin_cases s
    · change k - r 1 * u + (P.output 2 - k - r 0 * t) = P.output 0
      simp only [g0] at hut'
      linarith
    · change k + u + (P.output 2 - k + t) = P.output 1
      simp only [g1] at hut
      linarith
    · change k + (P.output 2 - k) = P.output 2
      ring
  · simp only [g0] at hut'
    simp only [g1] at hut
    fin_cases i
    · refine hmin 0 t (P.output 2 - k) (fun x hx => ?_) _ ?_ ?_ rfl
      · have h0 : 0 ≤ t * D 0 0 x := mul_nonneg_of_nonpos_of_nonpos ht (hlow 0 x hx).le
        exact ⟨fun hxa => mul_nonpos_of_nonneg_of_nonpos h0
          (sub_nonpos.2 (hfst hx (hint 0) hxa)), fun hxa => mul_nonneg h0
          (sub_nonneg.2 (hfst (hint 0) hx hxa))⟩
      · change P.output 0 - (k - r 1 * u) = _
        linarith
      · change P.output 1 - (k + u) = _
        linarith
    · refine hmin 1 u k (fun x hx => ?_) _ ?_ ?_ ?_
      · have h0 : u * D 1 0 x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hu (hlow 1 x hx).le
        exact ⟨fun hxa => mul_nonpos_of_nonpos_of_nonneg h0
          (sub_nonneg.2 (hsnd hx (hint 1) hxa)), fun hxa => mul_nonneg_of_nonpos_of_nonpos h0
          (sub_nonpos.2 (hsnd (hint 1) hx hxa))⟩
      · change P.output 0 - (P.output 2 - k - r 0 * t) = _
        linarith
      · change P.output 1 - (P.output 2 - k + t) = _
        linarith
      · change P.output 2 - (P.output 2 - k) = _
        ring

end TwoPartners

end Partnership

end

end GameTheoryLib
