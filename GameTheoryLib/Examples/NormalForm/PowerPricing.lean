module

public import GameTheoryLib.Examples.Repeated.PowerCooperation
public import GameTheoryLib.NormalForm.Supermodular
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Order.CompleteLatticeIntervals

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Power control with a price

This continues the example `PowerControl`: several transmitters share one channel, and each one
wants many successful transmissions per unit of power. In the equilibrium, all of them use too much
power. Now each user `i` pays the price `c i` for each unit of power.

As in the source, each power has a lower limit. It is so high that the success rate is concave for
all possible ratios.

- The game is supermodular (`isSupermodular_pricedGame`): if the others use more power, then more
  own power becomes more attractive.
- With positive prices, there is exactly one equilibrium (`existsUnique_isNashEquilibrium_priced`).
  The source proves existence and refers to simulations for uniqueness.
- If a price goes up, then no user uses more power (`IsNashEquilibrium.le_of_price_le`).
- With the right prices, the users choose the powers that are best for all of them
  (`isNashEquilibrium_cooperationPrice_iff`). Each user then has a higher payoff than without
  prices, if we do not count the payments (`efficiency_lt_of_isTarget`).

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), §7.4.
-/

namespace GameTheoryLib.Examples.PowerControl

public section

open Function Set StrategicGame
open scoped NNReal Topology

/-! ### Success rates that are concave above a ratio -/

/-- The success rate `f` has the derivative `f'` for all ratios from `β₀` on, and it is concave
there. In the source, `β₀` is the inflection point of a success rate with the shape of an `S`. -/
structure IsConcaveAbove (f f' : ℝ → ℝ) (β₀ : ℝ) : Prop where
  /-- The ratio is positive. -/
  pos : 0 < β₀
  /-- The function `f'` is the derivative. -/
  hasDerivAt : ∀ x, β₀ ≤ x → HasDerivAt f (f' x) x
  /-- The derivative does not increase. -/
  antitoneOn : AntitoneOn f' (Ici β₀)

/-- The success rate `exp (-c / x)` is concave for all ratios from `c / 2` on. -/
theorem isConcaveAbove_exp {c : ℝ} (hc : 0 < c) :
    IsConcaveAbove (fun x => Real.exp (-(c / x))) (fun x => Real.exp (-(c / x)) * (c / x ^ 2))
      (c / 2) := by
  have hderiv (x : ℝ) (hx : c / 2 ≤ x) : HasDerivAt (fun x => Real.exp (-(c / x)))
      (Real.exp (-(c / x)) * (c / x ^ 2)) x := by
    have hx₀ : x ≠ 0 := by linarith
    have h : HasDerivAt (fun x => -(c / x)) (c / x ^ 2) x := by
      simp only [div_eq_mul_inv]
      exact ((hasDerivAt_inv hx₀).const_mul c).fun_neg.congr_deriv (by ring)
    exact h.exp
  refine ⟨half_pos hc, hderiv, fun x hx y _ hxy => ?_⟩
  have hx₀ : 0 < x := (half_pos hc).trans_le hx
  have hy₀ : 0 < y := hx₀.trans_le hxy
  -- With `u = c / y ≤ t = c / x ≤ 2`, compare `u ^ 2 * exp (-u)` and `t ^ 2 * exp (-t)`.
  have ht : c / x ≤ 2 := (div_le_iff₀ hx₀).2 (by linarith [mem_Ici.1 hx])
  have hu : 0 < c / y := div_pos hc hy₀
  have hut : c / y ≤ c / x := div_le_div_of_nonneg_left hc.le hx₀ hxy
  have hform (z : ℝ) (hz : 0 < z) :
      Real.exp (-(c / z)) * (c / z ^ 2) = (c / z * Real.exp (-(c / z) / 2)) ^ 2 / c := by
    rw [mul_pow, ← Real.exp_nat_mul]
    have : ((2 : ℕ) : ℝ) * (-(c / z) / 2) = -(c / z) := by push_cast; ring
    rw [this]
    field_simp
  rw [hform x hx₀, hform y hy₀]
  generalize c / x = t at ht hut
  generalize c / y = u at hu hut
  have hkey : u * Real.exp (-u / 2) ≤ t * Real.exp (-t / 2) := by
    have h₁ : (t - u) / 2 + 1 ≤ Real.exp ((t - u) / 2) := Real.add_one_le_exp _
    have h₂ : Real.exp (-u / 2) = Real.exp ((t - u) / 2) * Real.exp (-t / 2) := by
      rw [← Real.exp_add]
      ring_nf
    have h₃ : -((t - u) / 2) + 1 ≤ Real.exp (-((t - u) / 2)) := Real.add_one_le_exp _
    have h₄ : Real.exp (-t / 2) = Real.exp (-((t - u) / 2)) * Real.exp (-u / 2) := by
      rw [← Real.exp_add]
      ring_nf
    rw [h₄, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    nlinarith
  gcongr

/-- What a user gains at the ratio `x` from a small increase of the power by a given factor, without
the price. -/
noncomputable def margin (f f' : ℝ → ℝ) (x : ℝ) : ℝ :=
  f' x * x - f x

variable {f f' : ℝ → ℝ} {β₀ : ℝ}

/-- At a higher ratio, more power is less attractive. -/
theorem IsConcaveAbove.margin_le (hf : IsConcaveAbove f f' β₀) {x y : ℝ} (hx : β₀ ≤ x)
    (hxy : x ≤ y) : margin f f' y ≤ margin f f' x := by
  have hx₀ : 0 < x := hf.pos.trans_le hx
  have hslope : f' y * (y - x) ≤ f y - f x := by
    rcases hxy.eq_or_lt with rfl | hlt
    · simp
    · obtain ⟨z, hz, he⟩ := exists_hasDerivAt_eq_slope f f' hlt
        (fun w hw => (hf.hasDerivAt w (hx.trans hw.1)).continuousAt.continuousWithinAt)
        fun w hw => hf.hasDerivAt w (hx.trans hw.1.le)
      have h₁ : f' y ≤ f' z := hf.antitoneOn (hx.trans hz.1.le) (hx.trans hxy) hz.2.le
      rw [eq_div_iff (sub_pos.2 hlt).ne'] at he
      rw [← he]
      exact mul_le_mul_of_nonneg_right h₁ (sub_pos.2 hlt).le
  have h₂ : f' y ≤ f' x := hf.antitoneOn hx (hx.trans hxy) hxy
  unfold margin
  nlinarith [mul_le_mul_of_nonneg_right h₂ hx₀.le]

/-! ### The payoff of one user -/

/-- The payoff of a user with the power `x`, if each unit of power adds `g` to the ratio and costs
`c`. -/
private noncomputable def net (R : ℝ) (f : ℝ → ℝ) (g c x : ℝ) : ℝ :=
  R * f (g * x) / x - c * x

private theorem hasDerivAt_net (hf : IsConcaveAbove f f' β₀) (R c : ℝ) {g x : ℝ} (hx : 0 < x)
    (hgx : β₀ ≤ g * x) :
    HasDerivAt (net R f g c) (R * margin f f' (g * x) / x ^ 2 - c) x := by
  have h₁ : HasDerivAt (fun x => f (g * x)) (f' (g * x) * g) x := by
    have := (hf.hasDerivAt (g * x) hgx).comp x ((hasDerivAt_id x).const_mul g)
    rwa [mul_one] at this
  have h₂ := ((h₁.const_mul R).div (hasDerivAt_id x) hx.ne').sub ((hasDerivAt_id x).const_mul c)
  refine h₂.congr_deriv ?_
  simp only [margin, id]
  ring

private theorem continuousOn_net (hf : IsConcaveAbove f f' β₀) (R c : ℝ) {g a : ℝ} (ha : 0 < a)
    (hg : 0 ≤ g) (hga : β₀ ≤ g * a) : ContinuousOn (net R f g c) (Ici a) := fun _ hx =>
  (hasDerivAt_net hf R c (ha.trans_le hx)
    (hga.trans (mul_le_mul_of_nonneg_left hx hg))).continuousAt.continuousWithinAt

/-- With more interference, that is with a lower gain, more power is more attractive. -/
private theorem net_sub_le (hf : IsConcaveAbove f f' β₀) {R : ℝ} (hR : 0 ≤ R) (c : ℝ)
    {g g' x y : ℝ} (hx : 0 < x) (hg' : 0 ≤ g') (hgg : g' ≤ g) (hgx : β₀ ≤ g' * x) (hxy : x ≤ y) :
    net R f g c y - net R f g c x ≤ net R f g' c y - net R f g' c x := by
  have hmono : MonotoneOn (fun z => net R f g' c z - net R f g c z) (Icc x y) := by
    have hd (z : ℝ) (hz : x ≤ z) := (hasDerivAt_net hf R c (hx.trans_le hz)
      (hgx.trans (mul_le_mul_of_nonneg_left hz hg'))).fun_sub
      (hasDerivAt_net hf R c (hx.trans_le hz)
        (hgx.trans (mul_le_mul hgg hz hx.le (hg'.trans hgg))))
    refine monotoneOn_of_deriv_nonneg (convex_Icc x y)
      (fun z hz => (hd z hz.1).continuousAt.continuousWithinAt)
      (fun z hz => (hd z (interior_subset hz).1).differentiableAt.differentiableWithinAt)
      fun z hz => ?_
    have hz' : x ≤ z := (interior_subset hz).1
    have hz₀ : 0 < z := hx.trans_le hz'
    have hm := hf.margin_le (hgx.trans (mul_le_mul_of_nonneg_left hz' hg'))
      (mul_le_mul_of_nonneg_right hgg hz₀.le)
    rw [(hd z hz').deriv, sub_sub_sub_cancel_right, sub_nonneg]
    gcongr
  have := hmono ⟨le_rfl, hxy⟩ ⟨hxy, le_rfl⟩ hxy
  dsimp only at this
  linarith

/-- The first-order condition is enough if the marginal payoff is not negative without the
price. -/
private theorem net_le_of_eq (hf : IsConcaveAbove f f' β₀) {R c g x y : ℝ} (hR : 0 ≤ R)
    (hg : 0 ≤ g) (hx : 0 < x) (hy : 0 < y) (hgx : β₀ ≤ g * x) (hgy : β₀ ≤ g * y)
    (hm : 0 ≤ margin f f' (g * x)) (hc : c = R * margin f f' (g * x) / x ^ 2) :
    net R f g c y ≤ net R f g c x := by
  have hd (z : ℝ) (hz : 0 < z) (hgz : β₀ ≤ g * z) := hasDerivAt_net hf R c hz hgz
  rcases le_total y x with hyx | hxy
  · refine monotoneOn_of_deriv_nonneg (convex_Icc y x)
      (fun z hz => (hd z (hy.trans_le hz.1)
        (hgy.trans (mul_le_mul_of_nonneg_left hz.1 hg))).continuousAt.continuousWithinAt)
      (fun z hz => (hd z (hy.trans_le (interior_subset hz).1) (hgy.trans
        (mul_le_mul_of_nonneg_left (interior_subset hz).1 hg))).differentiableAt
          |>.differentiableWithinAt)
      (fun z hz => ?_) ⟨le_rfl, hyx⟩ ⟨hyx, le_rfl⟩ hyx
    have hz := interior_subset hz
    have hz₀ := hy.trans_le hz.1
    have hgz := hgy.trans (mul_le_mul_of_nonneg_left hz.1 hg)
    have h₁ := hf.margin_le hgz (mul_le_mul_of_nonneg_left hz.2 hg)
    rw [(hd z hz₀ hgz).deriv, hc, sub_nonneg]
    have h₂ : z ≤ x := hz.2
    have h₃ : 0 ≤ R * margin f f' (g * x) := mul_nonneg hR hm
    calc R * margin f f' (g * x) / x ^ 2 ≤ R * margin f f' (g * x) / z ^ 2 := by gcongr
      _ ≤ R * margin f f' (g * z) / z ^ 2 := by gcongr
  · refine antitoneOn_of_deriv_nonpos (convex_Icc x y)
      (fun z hz => (hd z (hx.trans_le hz.1)
        (hgx.trans (mul_le_mul_of_nonneg_left hz.1 hg))).continuousAt.continuousWithinAt)
      (fun z hz => (hd z (hx.trans_le (interior_subset hz).1) (hgx.trans
        (mul_le_mul_of_nonneg_left (interior_subset hz).1 hg))).differentiableAt
          |>.differentiableWithinAt)
      (fun z hz => ?_) ⟨le_rfl, hxy⟩ ⟨hxy, le_rfl⟩ hxy
    have hz := interior_subset hz
    have hz₀ := hx.trans_le hz.1
    have hgz := hgx.trans (mul_le_mul_of_nonneg_left hz.1 hg)
    have h₁ := hf.margin_le hgx (mul_le_mul_of_nonneg_left hz.1 hg)
    rw [(hd z hz₀ hgz).deriv, hc, sub_nonpos]
    have h₂ : x ≤ z := hz.1
    have h₃ : 0 ≤ R * margin f f' (g * x) := mul_nonneg hR hm
    calc R * margin f f' (g * z) / z ^ 2 ≤ R * margin f f' (g * x) / z ^ 2 := by gcongr
      _ ≤ R * margin f f' (g * x) / x ^ 2 := by gcongr

/-- If all lower powers down to `a` are not better, then the marginal payoff is not negative. -/
private theorem le_margin_of_forall_le (hf : IsConcaveAbove f f' β₀) {R c g x a : ℝ} (hx : 0 < x)
    (hgx : β₀ ≤ g * x) (hax : a < x) (h : ∀ y ∈ Ioo a x, net R f g c y ≤ net R f g c x) :
    c * x ^ 2 ≤ R * margin f f' (g * x) := by
  suffices h₀ : 0 ≤ R * margin f f' (g * x) / x ^ 2 - c by
    rwa [sub_nonneg, le_div_iff₀ (by positivity)] at h₀
  have hs := ((hasDerivAt_iff_tendsto_slope.1 (hasDerivAt_net hf R c hx hgx))).mono_left
    (nhdsWithin_mono x fun y (hy : y ∈ Iio x) => hy.ne)
  refine ge_of_tendsto hs ?_
  filter_upwards [Ioo_mem_nhdsLT hax] with y hy
  rw [slope_def_field]
  exact div_nonneg_of_nonpos (sub_nonpos.2 (h y hy)) (sub_neg.2 hy.2).le

/-- If all higher powers up to `b` are not better, then the marginal payoff is not positive. -/
private theorem margin_le_of_forall_le (hf : IsConcaveAbove f f' β₀) {R c g x b : ℝ} (hx : 0 < x)
    (hgx : β₀ ≤ g * x) (hxb : x < b) (h : ∀ y ∈ Ioo x b, net R f g c y ≤ net R f g c x) :
    R * margin f f' (g * x) ≤ c * x ^ 2 := by
  suffices h₀ : R * margin f f' (g * x) / x ^ 2 - c ≤ 0 by
    rwa [sub_nonpos, div_le_iff₀ (by positivity)] at h₀
  have hs := ((hasDerivAt_iff_tendsto_slope.1 (hasDerivAt_net hf R c hx hgx))).mono_left
    (nhdsWithin_mono x fun y (hy : y ∈ Ioi x) => ne_of_gt hy)
  refine le_of_tendsto hs ?_
  filter_upwards [Ioo_mem_nhdsGT hxb] with y hy
  rw [slope_def_field]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (h y hy)) (sub_pos.2 hy.1).le

/-! ### The game with prices -/

variable {N : Type*} [Fintype N] [DecidableEq N]

/-- The power control game with the price `c i` for each unit of power of user `i`. The powers of
user `i` are between `L i` and `P i`.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), equations
(7.9) and (7.10), where all users have the same price. -/
@[expose]
noncomputable def pricedGame (h : N → ℝ≥0) (s : ℝ≥0) (R : N → ℝ) (f : ℝ → ℝ) (c : N → ℝ)
    (L P : N → ℝ≥0) : StrategicGame N ℝ where
  strategy i := Icc (L i) (P i)
  payoff p i := efficiency h s R f (fun j => p j) i - c i * (p i : ℝ≥0)

variable {h : N → ℝ≥0} {s : ℝ≥0} {R : N → ℝ} {c c' : N → ℝ} {L P : N → ℝ≥0} {β γ : ℝ}

omit [Fintype N] in
private theorem update_coe_Icc (p : ∀ i, Icc (L i) (P i)) (i : N) (a : Icc (L i) (P i)) :
    (fun j => (update p i a j : ℝ≥0)) = update (fun j => (p j : ℝ≥0)) i a :=
  funext (apply_update (fun j (b : Icc (L j) (P j)) => (b : ℝ≥0)) p i a)

private theorem payoff_update (p : ∀ i, Icc (L i) (P i)) (i : N) (a : Icc (L i) (P i)) :
    (pricedGame h s R f c L P).payoff (update p i a) i =
      net (R i) f (h i / interference h s (fun j => p j) i) (c i) (a : ℝ≥0) := by
  change efficiency h s R f (fun j => (update p i a j : ℝ≥0)) i -
    c i * ((update p i a i : Icc (L i) (P i)) : ℝ≥0) = _
  rw [update_coe_Icc, efficiency, interference_update, update_self, update_self, net,
    div_mul_eq_mul_div]

private theorem payoff_eq (p : ∀ i, Icc (L i) (P i)) (i : N) :
    (pricedGame h s R f c L P).payoff p i =
      net (R i) f (h i / interference h s (fun j => p j) i) (c i) (p i : ℝ≥0) := by
  refine Eq.trans ?_ (payoff_update p i (p i))
  exact congrArg (fun q => (pricedGame h s R f c L P).payoff q i) (update_eq_self i p).symm

private theorem interference_mono {p q : N → ℝ≥0} (hpq : p ≤ q) (i : N) :
    interference h s p i ≤ interference h s q i := by
  unfold interference
  gcongr with j
  exact hpq j

private theorem interference_pos (hs : 0 < s) (p : N → ℝ≥0) (i : N) :
    0 < interference h s p i :=
  add_pos_of_pos_of_nonneg hs zero_le

/-- The lower limits are so high that all ratios are at least `β₀`. -/
private theorem le_ratio (hs : 0 < s) (hL : ∀ i, β₀ * interference h s P i ≤ h i * L i)
    (hβ₀ : 0 < β₀) (p : ∀ i, Icc (L i) (P i)) (i : N) {x : ℝ} (hx : L i ≤ x) :
    β₀ ≤ h i / interference h s (fun j => p j) i * x := by
  have hI : (0 : ℝ) < interference h s (fun j => p j) i := by
    exact_mod_cast interference_pos hs _ i
  have hle : (interference h s (fun j => p j) i : ℝ) ≤ interference h s P i := by
    exact_mod_cast interference_mono (fun j => (p j).2.2) i
  rw [div_mul_eq_mul_div, le_div_iff₀ hI]
  exact ((mul_le_mul_of_nonneg_left hle hβ₀.le).trans (hL i)).trans
    (mul_le_mul_of_nonneg_left hx (h i).2)

private theorem lower_pos (hs : 0 < s) (hL : ∀ i, β₀ * interference h s P i ≤ h i * L i)
    (hβ₀ : 0 < β₀) (i : N) : (0 : ℝ) < L i := by
  have hI : (0 : ℝ) < interference h s P i := by exact_mod_cast interference_pos hs _ i
  exact pos_of_mul_pos_right ((mul_pos hβ₀ hI).trans_le (hL i)) (h i).2

private theorem increasing_differences (hs : 0 < s) (hR : ∀ i, 0 ≤ R i)
    (hf : IsConcaveAbove f f' β₀) (hL : ∀ i, β₀ * interference h s P i ≤ h i * L i)
    {p q : ∀ i, Icc (L i) (P i)} (hpq : p ≤ q) (i : N) {x y : Icc (L i) (P i)} (hxy : x ≤ y) :
    (pricedGame h s R f c L P).payoff (update p i y) i -
        (pricedGame h s R f c L P).payoff (update p i x) i ≤
      (pricedGame h s R f c L P).payoff (update q i y) i -
        (pricedGame h s R f c L P).payoff (update q i x) i := by
  rw [payoff_update, payoff_update, payoff_update, payoff_update]
  have hIp : (0 : ℝ) < interference h s (fun j => p j) i := by
    exact_mod_cast interference_pos hs _ i
  have hI : (interference h s (fun j => p j) i : ℝ) ≤ interference h s (fun j => q j) i := by
    exact_mod_cast interference_mono (fun j => hpq j) i
  exact net_sub_le hf (hR i) (c i)
    ((lower_pos hs hL hf.pos i).trans_le (by exact_mod_cast x.2.1)) (by positivity)
    (div_le_div_of_nonneg_left (h i).2 hIp hI)
    (le_ratio hs hL hf.pos q i (by exact_mod_cast x.2.1)) (by exact_mod_cast hxy)

/-- **The game with prices is supermodular.** If the others use more power, then more own power
becomes more attractive. -/
theorem isSupermodular_pricedGame (hs : 0 < s) (hR : ∀ i, 0 ≤ R i)
    (hf : IsConcaveAbove f f' β₀) (hL : ∀ i, β₀ * interference h s P i ≤ h i * L i) :
    letI (i : N) : Lattice ((pricedGame h s R f c L P).strategy i) :=
      (inferInstance : Lattice (Icc (L i) (P i)))
    (pricedGame h s R f c L P).IsSupermodular :=
  letI (i : N) : Lattice ((pricedGame h s R f c L P).strategy i) :=
    (inferInstance : Lattice (Icc (L i) (P i)))
  .of_total (fun i => le_total (α := Icc (L i) (P i))) fun _ _ hpq i _ _ hxy =>
    increasing_differences hs hR hf hL hpq i hxy

/-- The game with prices has an equilibrium, for all prices.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), §7.4. -/
theorem exists_isNashEquilibrium_priced (hs : 0 < s) (hR : ∀ i, 0 ≤ R i)
    (hf : IsConcaveAbove f f' β₀) (hLP : ∀ i, L i ≤ P i)
    (hL : ∀ i, β₀ * interference h s P i ≤ h i * L i) (c : N → ℝ) :
    ∃ p, (pricedGame h s R f c L P).IsNashEquilibrium p := by
  let _ (i : N) : CompleteLattice ((pricedGame h s R f c L P).strategy i) :=
    have := Fact.mk (hLP i)
    (inferInstance : CompleteLattice (Icc (L i) (P i)))
  let _ (i : N) : TopologicalSpace ((pricedGame h s R f c L P).strategy i) :=
    (inferInstance : TopologicalSpace (Icc (L i) (P i)))
  have _ (i : N) : CompactSpace ((pricedGame h s R f c L P).strategy i) :=
    (inferInstance : CompactSpace (Icc (L i) (P i)))
  have _ (i : N) : ClosedIciTopology ((pricedGame h s R f c L P).strategy i) :=
    (inferInstance : ClosedIciTopology (Icc (L i) (P i)))
  have hG : (pricedGame h s R f c L P).IsSupermodular :=
    .of_total (fun i => le_total (α := Icc (L i) (P i))) fun _ _ hpq i _ _ hxy =>
      increasing_differences hs hR hf hL hpq i hxy
  obtain ⟨p, hp, -⟩ := hG.exists_isGreatest_isNashEquilibrium
    fun (p : ∀ i, Icc (L i) (P i)) i => Continuous.upperSemicontinuous <| by
      have hcont : Continuous fun a : Icc (L i) (P i) =>
          net (R i) f (h i / interference h s (fun j => p j) i) (c i) (a : ℝ≥0) :=
        (continuousOn_net hf (R i) (c i) (lower_pos hs hL hf.pos i) (by positivity)
          (le_ratio hs hL hf.pos p i le_rfl)).comp_continuous
            (NNReal.continuous_coe.comp continuous_subtype_val) fun a => by exact_mod_cast a.2.1
      exact hcont.congr fun a => (payoff_update p i a).symm
  exact ⟨p, hp⟩

/-- **Higher prices lead to lower powers.** If no price goes down and all new prices are positive,
then no user uses more power in the new equilibrium. -/
theorem IsNashEquilibrium.le_of_price_le (hs : 0 < s) (hR : ∀ i, 0 ≤ R i)
    (hf : IsConcaveAbove f f' β₀) (hL : ∀ i, β₀ * interference h s P i ≤ h i * L i)
    (hc' : ∀ i, 0 < c' i) (hcc : c ≤ c') {p q : ∀ i, Icc (L i) (P i)}
    (hp : (pricedGame h s R f c L P).IsNashEquilibrium p)
    (hq : (pricedGame h s R f c' L P).IsNashEquilibrium q) : q ≤ p := by
  by_contra hnot
  have hpos (r : ∀ i, Icc (L i) (P i)) (i : N) : (0 : ℝ) < (r i : ℝ≥0) :=
    (lower_pos hs hL hf.pos i).trans_le (by exact_mod_cast (r i).2.1)
  obtain ⟨k, hk⟩ : ∃ k, ¬ q k ≤ p k := by simpa [Pi.le_def] using hnot
  -- Look at the user whose power grows by the largest factor `t`.
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ
    (fun j => ((q j : ℝ≥0) : ℝ) / (p j : ℝ≥0)) ⟨k, Finset.mem_univ k⟩
  set t : ℝ := ((q i : ℝ≥0) : ℝ) / (p i : ℝ≥0) with ht
  have ht₁ : 1 < t := by
    refine lt_of_lt_of_le ?_ (hi k (Finset.mem_univ k))
    rw [one_lt_div (hpos p k)]
    exact_mod_cast not_le.1 hk
  have hqi : ((q i : ℝ≥0) : ℝ) = t * (p i : ℝ≥0) := (div_mul_cancel₀ _ (hpos p i).ne').symm
  have hlt : ((p i : ℝ≥0) : ℝ) < (q i : ℝ≥0) := by
    rw [hqi]
    exact lt_mul_of_one_lt_left (hpos p i) ht₁
  have hIp : (0 : ℝ) < interference h s (fun j => p j) i := by
    exact_mod_cast interference_pos hs _ i
  have hIq : (0 : ℝ) < interference h s (fun j => q j) i := by
    exact_mod_cast interference_pos hs _ i
  -- The interference grows by at most this factor, so the ratio does not go down.
  have hI : (interference h s (fun j => q j) i : ℝ) ≤
      t * interference h s (fun j => p j) i := by
    simp only [interference]
    push_cast
    rw [mul_add, Finset.mul_sum]
    refine add_le_add (le_mul_of_one_le_left s.2 ht₁.le) (Finset.sum_le_sum fun j _ => ?_)
    have h₁ := (div_le_iff₀ (hpos p j)).1 (hi j (Finset.mem_univ j))
    calc (h j * (q j : ℝ≥0) : ℝ) ≤ h j * (t * (p j : ℝ≥0)) :=
          mul_le_mul_of_nonneg_left h₁ (h j).2
      _ = t * (h j * (p j : ℝ≥0)) := by ring
  have hratio : h i / interference h s (fun j => p j) i * ((p i : ℝ≥0) : ℝ) ≤
      h i / interference h s (fun j => q j) i * ((q i : ℝ≥0) : ℝ) := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff₀ hIp hIq, hqi]
    calc (h i * (p i : ℝ≥0) * interference h s (fun j => q j) i : ℝ) ≤
        h i * (p i : ℝ≥0) * (t * interference h s (fun j => p j) i) := by gcongr
      _ = h i * (t * (p i : ℝ≥0)) * interference h s (fun j => p j) i := by ring
  have hm := hf.margin_le (le_ratio hs hL hf.pos p i (by exact_mod_cast (p i).2.1)) hratio
  -- The user wants neither more power at `p` nor less power at `q`.
  have hdev (r : ∀ i, Icc (L i) (P i)) (d : N → ℝ)
      (hr : (pricedGame h s R f d L P).IsNashEquilibrium r) (y : ℝ) (hy₀ : (L i : ℝ) ≤ y)
      (hy₁ : y ≤ P i) : net (R i) f (h i / interference h s (fun j => r j) i) (d i) y ≤
        net (R i) f (h i / interference h s (fun j => r j) i) (d i) (r i : ℝ≥0) := by
    have hy : 0 ≤ y := (L i).2.trans hy₀
    have h₁ := hr i (⟨⟨y, hy⟩, hy₀, hy₁⟩ : Icc (L i) (P i))
    rw [payoff_eq] at h₁
    exact (payoff_update r i ⟨⟨y, hy⟩, hy₀, hy₁⟩).symm.trans_le h₁
  have h₁ := margin_le_of_forall_le hf (hpos p i)
    (le_ratio hs hL hf.pos p i (by exact_mod_cast (p i).2.1)) hlt fun y hy =>
      hdev p c hp y (le_trans (by exact_mod_cast (p i).2.1) hy.1.le)
        (hy.2.le.trans (by exact_mod_cast (q i).2.2))
  have h₂ := le_margin_of_forall_le hf (hpos q i)
    (le_ratio hs hL hf.pos q i (by exact_mod_cast (q i).2.1)) hlt fun y hy =>
      hdev q c' hq y (le_trans (by exact_mod_cast (p i).2.1) hy.1.le)
        (hy.2.le.trans (by exact_mod_cast (q i).2.2))
  have h₃ := mul_le_mul_of_nonneg_left hm (hR i)
  have h₄ : c i * ((p i : ℝ≥0) : ℝ) ^ 2 ≤ c' i * ((p i : ℝ≥0) : ℝ) ^ 2 :=
    mul_le_mul_of_nonneg_right (hcc i) (sq_nonneg _)
  have h₅ : c' i * ((p i : ℝ≥0) : ℝ) ^ 2 < c' i * ((q i : ℝ≥0) : ℝ) ^ 2 :=
    mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hlt (hpos p i).le two_ne_zero) (hc' i)
  linarith

/-- **With positive prices, there is exactly one equilibrium.** The source proves existence and
refers to simulations for uniqueness. -/
theorem existsUnique_isNashEquilibrium_priced (hs : 0 < s) (hR : ∀ i, 0 ≤ R i)
    (hf : IsConcaveAbove f f' β₀) (hLP : ∀ i, L i ≤ P i)
    (hL : ∀ i, β₀ * interference h s P i ≤ h i * L i) (hc : ∀ i, 0 < c i) :
    ∃! p, (pricedGame h s R f c L P).IsNashEquilibrium p := by
  obtain ⟨p, hp⟩ := exists_isNashEquilibrium_priced hs hR hf hLP hL c
  exact ⟨p, hp, fun q hq => le_antisymm (α := ∀ i, Icc (L i) (P i))
    (IsNashEquilibrium.le_of_price_le hs hR hf hL hc le_rfl hp hq)
    (IsNashEquilibrium.le_of_price_le hs hR hf hL hc le_rfl hq hp)⟩

/-- **Prices for given powers.** Take powers for which no user would like to use less power without
prices. The powers are an equilibrium if each user pays the marginal gain of more power. -/
theorem isNashEquilibrium_of_price_eq (hs : 0 < s) (hR : ∀ i, 0 ≤ R i)
    (hf : IsConcaveAbove f f' β₀) (hL : ∀ i, β₀ * interference h s P i ≤ h i * L i)
    {p : ∀ i, Icc (L i) (P i)}
    (hm : ∀ i, 0 ≤ margin f f' (h i * (p i : ℝ≥0) / interference h s (fun j => p j) i))
    (hc : ∀ i, c i = R i * margin f f' (h i * (p i : ℝ≥0) / interference h s (fun j => p j) i) /
      ((p i : ℝ≥0) : ℝ) ^ 2) : (pricedGame h s R f c L P).IsNashEquilibrium p := by
  intro i (a : Icc (L i) (P i))
  have hpos (b : Icc (L i) (P i)) : (0 : ℝ) < (b : ℝ≥0) :=
    (lower_pos hs hL hf.pos i).trans_le (by exact_mod_cast b.2.1)
  refine (payoff_update p i a).trans_le (le_of_le_of_eq ?_ (payoff_eq p i).symm)
  refine net_le_of_eq hf (hR i) (by positivity) (hpos _) (hpos _)
    (le_ratio hs hL hf.pos p i (by exact_mod_cast (p i).2.1))
    (le_ratio hs hL hf.pos p i (by exact_mod_cast a.2.1)) ?_ ?_
  · rw [div_mul_eq_mul_div]
    exact hm i
  · rw [div_mul_eq_mul_div]
    exact hc i

/-! ### Prices for the best common powers -/

/-- At the best ratio under the load `b`, a user without followers would like to use more power. -/
theorem IsConcaveAbove.margin_eq (hf : IsConcaveAbove f f' β₀) {b : ℝ} (hγ : IsTarget f b γ)
    (hle : β₀ ≤ γ) : margin f f' γ = f γ * (b * γ) / (1 - b * γ) := by
  have hγ₀ := hγ.pos
  have hd : 0 < 1 - b * γ := sub_pos.2 hγ.mul_lt_one
  have hmax : IsLocalMax (loadedEfficiency f b) γ := by
    have h₁ : ∀ᶠ x in 𝓝 γ, b * x < 1 :=
      (continuous_const.mul continuous_id).tendsto γ |>.eventually_lt_const hγ.mul_lt_one
    filter_upwards [h₁, lt_mem_nhds hγ₀] with x hx hx₀
    rcases eq_or_ne x γ with rfl | hne
    · exact le_rfl
    · exact (hγ.lt_of_ne x hx₀.le hx hne).le
  have hderiv : HasDerivAt (loadedEfficiency f b)
      (((f' γ * (1 - b * γ) + f γ * -b) * γ - f γ * (1 - b * γ)) / γ ^ 2) γ := by
    have h₁ : HasDerivAt (fun x => 1 - b * x) (-b) γ := by
      simpa using ((hasDerivAt_id γ).const_mul b).const_sub 1
    change HasDerivAt (fun x => f x * (1 - b * x) / x) _ γ
    exact (((hf.hasDerivAt γ hle).fun_mul h₁).fun_div (hasDerivAt_id' γ) hγ₀.ne').congr_deriv
      (by rw [mul_one])
  have h₀ := hmax.hasDerivAt_eq_zero hderiv
  rw [div_eq_zero_iff, or_iff_left (pow_ne_zero 2 hγ₀.ne')] at h₀
  rw [margin, eq_div_iff hd.ne']
  linear_combination h₀

/-- The price of power that makes the users choose the best common ratio `γ`. Here `b` is the
number of the other users. -/
@[expose]
noncomputable def cooperationPrice (h : N → ℝ≥0) (s : ℝ≥0) (R : N → ℝ) (f : ℝ → ℝ) (γ : ℝ)
    (i : N) : ℝ :=
  R i * h i ^ 2 * f γ * ((Fintype.card N : ℝ) - 1) * (1 - ((Fintype.card N : ℝ) - 1) * γ) /
    (s ^ 2 * γ)

/-- **Prices lead to the best common powers.** Let `γ` be the best ratio if all users have the same
received power. With the right prices, the powers for this ratio are the only equilibrium. If all
users have the same rate and the same channel gain, then they pay the same price. -/
theorem isNashEquilibrium_cooperationPrice_iff [Nontrivial N] (hh : ∀ i, 0 < h i) (hs : 0 < s)
    (hR : ∀ i, 0 < R i) (hf : IsConcaveAbove f f' β₀)
    (hL : ∀ i, β₀ * interference h s P i ≤ h i * L i)
    (hγ : IsTarget f ((Fintype.card N : ℝ) - 1) γ) (hle : β₀ ≤ γ)
    (hmem : ∀ i, equalPowers h s γ i ∈ Icc (L i) (P i)) {p : ∀ i, Icc (L i) (P i)} :
    (pricedGame h s R f (cooperationPrice h s R f γ) L P).IsNashEquilibrium p ↔
      ∀ i, (p i : ℝ≥0) = equalPowers h s γ i := by
  have hb : (0 : ℝ) < (Fintype.card N : ℝ) - 1 :=
    sub_pos.2 (by exact_mod_cast Fintype.one_lt_card (α := N))
  have hγ₀ := hγ.pos
  have hd : 0 < 1 - ((Fintype.card N : ℝ) - 1) * γ := sub_pos.2 hγ.mul_lt_one
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have hh' (i : N) : (0 : ℝ) < h i := by exact_mod_cast hh i
  have hfγ : 0 < f γ := by
    have h₁ := hγ.value_pos
    rw [loadedEfficiency, div_pos_iff_of_pos_right hγ₀] at h₁
    exact pos_of_mul_pos_left h₁ hd.le
  have hprice (i : N) : 0 < cooperationPrice h s R f γ i := by
    have := hR i
    have := hh' i
    unfold cooperationPrice
    positivity
  let e : ∀ i, Icc (L i) (P i) := fun i => ⟨equalPowers h s γ i, hmem i⟩
  have hratio (i : N) : h i * equalPowers h s γ i / interference h s (equalPowers h s γ) i = γ := by
    rw [mul_equalPowers hh hγ₀.le hγ.mul_lt_one, interference_equalPowers hh hγ₀.le hγ.mul_lt_one,
      div_div_div_cancel_right₀ hd.ne', mul_div_cancel_left₀ _ hs'.ne']
  have hm := hf.margin_eq hγ hle
  have he : (pricedGame h s R f (cooperationPrice h s R f γ) L P).IsNashEquilibrium e := by
    refine isNashEquilibrium_of_price_eq hs (fun i => (hR i).le) hf hL (fun i => ?_) fun i => ?_
    · change 0 ≤ margin f f' (h i * equalPowers h s γ i / interference h s (equalPowers h s γ) i)
      rw [hratio, hm]
      positivity
    · change _ = R i * margin f f' (h i * equalPowers h s γ i /
        interference h s (equalPowers h s γ) i) / (equalPowers h s γ i : ℝ) ^ 2
      have hp : (equalPowers h s γ i : ℝ) =
          s * γ / (1 - ((Fintype.card N : ℝ) - 1) * γ) / h i := by
        rw [← mul_equalPowers hh hγ₀.le hγ.mul_lt_one i, mul_div_cancel_left₀ _ (hh' i).ne']
      have := (hh' i).ne'
      rw [hratio, hm, hp, cooperationPrice]
      field_simp
  constructor
  · intro hp i
    have := (existsUnique_isNashEquilibrium_priced hs (fun i => (hR i).le) hf
      (fun i => (hmem i).1.trans (hmem i).2) hL hprice).unique hp he
    exact congrArg Subtype.val (congrFun this i)
  · intro hp
    have : p = e := funext fun i => Subtype.ext (hp i)
    rw [this]
    exact he

/-- **Everybody has a higher payoff than without prices.** The payments are not part of the payoffs
here. -/
theorem efficiency_lt_of_isTarget [Nontrivial N] (hh : ∀ i, 0 < h i) (hs : 0 < s)
    (hR : ∀ i, 0 < R i) (hf : IsConcaveAbove f f' β₀) {β : ℝ≥0} (hβ : IsPeak f β)
    (hβ₁ : ((Fintype.card N : ℝ) - 1) * β < 1) (hγ : IsTarget f ((Fintype.card N : ℝ) - 1) γ)
    (hle : β₀ ≤ γ) {q : N → ℝ≥0} (hq : (game h s R f).IsNashEquilibrium q) (i : N) :
    efficiency h s R f q i < efficiency h s R f (equalPowers h s γ) i := by
  have hb : (0 : ℝ) < (Fintype.card N : ℝ) - 1 :=
    sub_pos.2 (by exact_mod_cast Fintype.one_lt_card (α := N))
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have hh' (i : N) : (0 : ℝ) < h i := by exact_mod_cast hh i
  have hqe : q = equalPowers h s β := funext fun j => by
    have h₁ := (isNashEquilibrium_iff hh hs hR hβ hβ₁ q).1 hq j
    have h₂ := mul_equalPowers (s := s) hh β.2 hβ₁ j
    rw [mul_comm (s : ℝ)] at h₂
    exact NNReal.coe_injective (mul_left_cancel₀ (hh' j).ne' (h₁.trans h₂.symm))
  -- At `β`, no user would like to change the power. At `γ`, all of them would like to use more.
  have hne : (β : ℝ) ≠ γ := by
    rintro rfl
    have h₁ := hf.margin_eq hβ.isTarget hle
    have h₂ := hf.margin_eq hγ hle
    have hfβ : 0 < f β := by
      have h₃ := hβ.isTarget.value_pos
      rw [loadedEfficiency, zero_mul, sub_zero, mul_one, div_pos_iff_of_pos_right hβ.pos] at h₃
      exact h₃
    have h₄ : 0 < f β * (((Fintype.card N : ℝ) - 1) * β) / (1 - ((Fintype.card N : ℝ) - 1) * β) :=
      div_pos (mul_pos hfβ (mul_pos hb hβ.pos)) (sub_pos.2 hβ₁)
    rw [← h₂, h₁, zero_mul, mul_zero, zero_div] at h₄
    exact h₄.false
  rw [hqe, efficiency_equalPowers hh hs β.coe_nonneg hβ₁, efficiency_equalPowers hh hs hγ.pos.le
    hγ.mul_lt_one]
  exact mul_lt_mul_of_pos_left (hγ.lt_of_ne β β.2 hβ₁ hne)
    (div_pos (mul_pos (hR i) (hh' i)) hs')

end

end GameTheoryLib.Examples.PowerControl
