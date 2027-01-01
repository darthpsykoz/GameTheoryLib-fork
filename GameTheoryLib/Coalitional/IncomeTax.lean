module

public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# An income tax and the fear of ruin

Many agents have incomes, and a majority can take the income of the minority and share it. But the
minority can refuse to work. Aumann and Kurz find the value of this game. The result is a tax: the
agent with the income `e` and the net income `x` pays

`e - x = u x / u' x - C`.

Here `C` is a credit which is the same for all agents. The number `u x / u' x` is the *fear of ruin*
(`fearOfRuin`). Suppose that an agent wins a small amount `ε` or loses everything. For a small `ε`,
the agent is indifferent if the probability of the loss is about `ε` divided by the fear of ruin
(`tendsto_boldness`).

We start from this equation and do not derive it from the game. We prove:

* there is exactly one net income for each agent and one credit for which the taxes add up to zero
  (`exists_isIncomeTax` and `IsIncomeTax.unique`);
* the credit is at least the mean income (`IsIncomeTax.integral_le`), so it is positive;
* between two agents with the same utility, at least one half of a difference of incomes is taxed,
  and never more than the whole difference (`marginal_tax_mem_Icc`);
* of two agents with the same income, the one with the larger fear of ruin pays more
  (`tax_le_tax_of_fearOfRuin_le`);
* for the utility `x ^ α`, the tax is `(e - m) / (1 + α)`, where `m` is the mean income
  (`isIncomeTax_rpow`).

Reference: Mertens, *Some Other Economic Applications of the Value*, in *Handbook of Game Theory* 3
(2002), ch. 58, §3 (Aumann and Kurz 1977).
-/

namespace GameTheoryLib.IncomeTax

public section

open MeasureTheory Set Filter
open scoped Topology

/-- The fear of ruin of an agent with the wealth `x`: the utility divided by the marginal utility.

Reference: Mertens, *Some Other Economic Applications of the Value* (2002), §3. -/
@[expose]
noncomputable def fearOfRuin (u : ℝ → ℝ) (x : ℝ) : ℝ := u x / deriv u x

/-- A utility of income that is zero for no income, increasing, concave and smooth. The derivative
does not have to exist at zero.

Reference: Mertens, *Some Other Economic Applications of the Value* (2002), §§2–3. -/
structure IsIncomeUtility (u : ℝ → ℝ) : Prop where
  /-- Ruin has the utility zero. -/
  map_zero : u 0 = 0
  /-- The utility is concave. -/
  concaveOn : ConcaveOn ℝ (Ici 0) u
  /-- The utility is continuous, also at zero. -/
  continuousOn : ContinuousOn u (Ici 0)
  /-- There is a marginal utility for each positive income. -/
  differentiableAt : ∀ x, 0 < x → DifferentiableAt ℝ u x
  /-- The marginal utility is positive. -/
  deriv_pos : ∀ x, 0 < x → 0 < deriv u x
  /-- The marginal utility is continuous. -/
  continuousOn_deriv : ContinuousOn (deriv u) (Ioi 0)

variable {u v : ℝ → ℝ} {x y e e' C : ℝ}

/-- **Fear of ruin and small bets.** Winning `ε` with probability `1 - p` and losing everything with
probability `p` is as good as `x` if `u x = (1 - p) * u (x + ε)`. Then `p / ε` tends to the inverse
of the fear of ruin if `ε` tends to zero.

Reference: Mertens, *Some Other Economic Applications of the Value* (2002), §3. -/
theorem tendsto_boldness (hu : IsIncomeUtility u) (hx : 0 < x) (hux : u x ≠ 0) {p : ℝ → ℝ}
    (hp : ∀ ε > 0, u x = (1 - p ε) * u (x + ε)) :
    Tendsto (fun ε => p ε / ε) (𝓝[>] 0) (𝓝 (fearOfRuin u x)⁻¹) := by
  have hd := (hu.differentiableAt x hx).hasDerivAt
  have h₁ : Tendsto (fun ε => ε⁻¹ • (u (x + ε) - u x)) (𝓝[>] 0) (𝓝 (deriv u x)) :=
    hd.tendsto_slope_zero_right
  have h₂ : Tendsto (fun ε => u (x + ε)) (𝓝[>] 0) (𝓝 (u x)) := by
    have h : Tendsto (fun ε => u (x + ε)) (𝓝 0) (𝓝 (u (x + 0))) :=
      (show ContinuousAt u (x + 0) by
        rw [add_zero]; exact hd.continuousAt).tendsto.comp
        (by fun_prop : Continuous fun ε : ℝ => x + ε).continuousAt
    rw [add_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  have h₃ := h₁.div h₂ hux
  rw [fearOfRuin, inv_div]
  refine h₃.congr' ?_
  filter_upwards [h₂.eventually_ne hux, self_mem_nhdsWithin] with ε hne hε
  have hε' : ε ≠ 0 := (mem_Ioi.1 hε).ne'
  have h := hp ε hε
  simp only [smul_eq_mul, Pi.div_apply]
  field_simp
  linarith

/-- There is no fear of ruin if there is nothing to lose. -/
theorem IsIncomeUtility.fearOfRuin_zero (hu : IsIncomeUtility u) : fearOfRuin u 0 = 0 := by
  rw [fearOfRuin, hu.map_zero, zero_div]

/-- The fear of ruin grows at least as fast as the wealth. -/
theorem IsIncomeUtility.sub_le_fearOfRuin_sub (hu : IsIncomeUtility u) (hx : 0 ≤ x) (hxy : x ≤ y) :
    y - x ≤ fearOfRuin u y - fearOfRuin u x := by
  rcases hxy.eq_or_lt with rfl | hlt
  · simp
  have hy : 0 < y := hx.trans_lt hlt
  have hdy := hu.deriv_pos y hy
  -- The tangent at `y` is above the utility.
  have h₁ : u x + deriv u y * (y - x) ≤ u y := by
    have := hu.concaveOn.le_slope_of_hasDerivAt hx hy.le hlt (hu.differentiableAt y hy).hasDerivAt
    rw [slope_def_field, le_div_iff₀ (sub_pos.2 hlt)] at this
    linarith
  have h₂ : fearOfRuin u x ≤ u x / deriv u y := by
    rcases hx.eq_or_lt with rfl | hx
    · rw [hu.fearOfRuin_zero, hu.map_zero, zero_div]
    · have h₀ : 0 ≤ u x := by
        have := hu.concaveOn.le_slope_of_hasDerivAt (mem_Ici.2 le_rfl) hx.le hx
          (hu.differentiableAt x hx).hasDerivAt
        rw [slope_def_field, hu.map_zero, sub_zero, sub_zero] at this
        have h := (hu.deriv_pos x hx).le.trans this
        have h' := mul_nonneg h hx.le
        rwa [div_mul_cancel₀ _ hx.ne'] at h'
      have h₃ : deriv u y ≤ deriv u x :=
        (hu.concaveOn.le_slope_of_hasDerivAt hx.le hy.le hlt
          (hu.differentiableAt y hy).hasDerivAt).trans
          (hu.concaveOn.slope_le_of_hasDerivAt hx.le hy.le hlt
            (hu.differentiableAt x hx).hasDerivAt)
      exact div_le_div_of_nonneg_left h₀ hdy h₃
  have h₄ : u x / deriv u y + (y - x) ≤ fearOfRuin u y := by
    rw [fearOfRuin, le_div_iff₀ hdy, add_mul, div_mul_cancel₀ _ hdy.ne']
    linarith
  linarith

/-- The fear of ruin is at least the wealth. -/
theorem IsIncomeUtility.le_fearOfRuin (hu : IsIncomeUtility u) (hx : 0 ≤ x) :
    x ≤ fearOfRuin u x := by
  have := hu.sub_le_fearOfRuin_sub le_rfl hx
  rwa [hu.fearOfRuin_zero, sub_zero, sub_zero] at this

/-- The fear of ruin is continuous, also at zero. -/
theorem IsIncomeUtility.continuousOn_fearOfRuin (hu : IsIncomeUtility u) :
    ContinuousOn (fearOfRuin u) (Ici 0) := by
  intro x hx
  rcases (mem_Ici.1 hx).eq_or_lt with rfl | hx
  · -- Near zero, the marginal utility is at least the marginal utility of `1`.
    have h₁ : Tendsto (fun x => u x / deriv u 1) (𝓝[Ici 0] 0) (𝓝 0) := by
      have := (hu.continuousOn 0 self_mem_Ici).tendsto.div_const (deriv u 1)
      rwa [hu.map_zero, zero_div] at this
    have h₂ : ∀ᶠ x in 𝓝[Ici 0] (0 : ℝ), x < 1 := nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)
    rw [ContinuousWithinAt, hu.fearOfRuin_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h₁ ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact (mem_Ici.1 hx).trans (hu.le_fearOfRuin hx)
    · filter_upwards [self_mem_nhdsWithin, h₂] with x hx hx1
      rcases (mem_Ici.1 hx).eq_or_lt with rfl | hx
      · rw [hu.fearOfRuin_zero, hu.map_zero, zero_div]
      · have h₃ : deriv u 1 ≤ deriv u x :=
          (hu.concaveOn.le_slope_of_hasDerivAt hx.le zero_le_one hx1
            (hu.differentiableAt 1 zero_lt_one).hasDerivAt).trans
            (hu.concaveOn.slope_le_of_hasDerivAt hx.le zero_le_one hx1
              (hu.differentiableAt x hx).hasDerivAt)
        have h₄ : 0 ≤ u x := by
          have h := mul_nonneg (hx.le.trans (hu.le_fearOfRuin hx.le)) (hu.deriv_pos x hx).le
          rwa [fearOfRuin, div_mul_cancel₀ _ (hu.deriv_pos x hx).ne'] at h
        exact div_le_div_of_nonneg_left h₄ (hu.deriv_pos 1 zero_lt_one) h₃
  · exact ((hu.differentiableAt x hx).continuousAt.div
      (hu.continuousOn_deriv.continuousAt (Ioi_mem_nhds hx)) (hu.deriv_pos x hx).ne')
      |>.continuousWithinAt

/-- **Marginal tax rates are between one half and one.** Two agents have the same utility and the
same credit. Then at least half of the difference of their incomes is taxed, and at most all of it.

Reference: Mertens, *Some Other Economic Applications of the Value* (2002), §3. -/
theorem marginal_tax_mem_Icc (hu : IsIncomeUtility u) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (he : e - x = fearOfRuin u x - C) (he' : e' - y = fearOfRuin u y - C) (hle : e ≤ e') :
    (e' - y) - (e - x) ∈ Icc ((e' - e) / 2) (e' - e) := by
  have hxy : x ≤ y := by
    by_contra! h
    have := hu.sub_le_fearOfRuin_sub hy h.le
    linarith
  have := hu.sub_le_fearOfRuin_sub hx hxy
  constructor <;> linarith

/-- **Fear of ruin is expensive.** Two agents have the same income and the same credit, and the
second one always has at least as much fear of ruin. Then the second one pays at least as much tax.

Reference: Mertens, *Some Other Economic Applications of the Value* (2002), §3. -/
theorem tax_le_tax_of_fearOfRuin_le (hu : IsIncomeUtility u) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hle : ∀ z, 0 ≤ z → fearOfRuin u z ≤ fearOfRuin v z) (he : e - x = fearOfRuin u x - C)
    (he' : e - y = fearOfRuin v y - C) : e - x ≤ e - y := by
  by_contra! h
  have h₁ := hu.sub_le_fearOfRuin_sub hx (by linarith : x ≤ y)
  have h₂ := hle y hy
  linarith

section Society

variable {T : Type*} [MeasurableSpace T] {μ : Measure T} {U : T → ℝ → ℝ} {w a a' : T → ℝ}
  {c c' : ℝ}

/-- The net incomes `a` and the credit `c` are an income tax for the incomes `w`: almost all agents
pay the fear of ruin minus the credit, and the taxes add up to zero.

Reference: Mertens, *Some Other Economic Applications of the Value* (2002), §3, equation (2). -/
structure IsIncomeTax (μ : Measure T) (U : T → ℝ → ℝ) (w a : T → ℝ) (c : ℝ) : Prop where
  /-- No net income is negative. -/
  nonneg : ∀ᵐ t ∂μ, 0 ≤ a t
  /-- The net incomes have a mean. -/
  integrable : Integrable a μ
  /-- The government keeps nothing. -/
  integral_eq : ∫ t, a t ∂μ = ∫ t, w t ∂μ
  /-- The tax is the fear of ruin at the net income, minus the credit. -/
  tax_eq : ∀ᵐ t ∂μ, w t - a t = fearOfRuin (U t) (a t) - c

/-- **There is only one income tax.** -/
theorem IsIncomeTax.unique [NeZero μ] (hU : ∀ t, IsIncomeUtility (U t))
    (h : IsIncomeTax μ U w a c) (h' : IsIncomeTax μ U w a' c') : c = c' ∧ a =ᵐ[μ] a' := by
  -- With a larger credit, all agents have more.
  have key {a a' : T → ℝ} {c c' : ℝ} (h : IsIncomeTax μ U w a c) (h' : IsIncomeTax μ U w a' c')
      (hc : c ≤ c') : a ≤ᵐ[μ] a' := by
    filter_upwards [h.nonneg, h'.nonneg, h.tax_eq, h'.tax_eq] with t h₁ h₂ h₃ h₄
    by_contra! hlt
    have := (hU t).sub_le_fearOfRuin_sub h₂ hlt.le
    linarith
  have key' {a a' : T → ℝ} {c c' : ℝ} (h : IsIncomeTax μ U w a c) (h' : IsIncomeTax μ U w a' c')
      (hc : c ≤ c') : a =ᵐ[μ] a' :=
    (integral_eq_iff_of_ae_le h.integrable h'.integrable (key h h' hc)).1
      (h.integral_eq.trans h'.integral_eq.symm)
  have hae : a =ᵐ[μ] a' := by
    rcases le_total c c' with hc | hc
    · exact key' h h' hc
    · exact (key' h' h hc).symm
  have : (ae μ).NeBot := ae_neBot.2 (NeZero.ne μ)
  obtain ⟨t, h₁, h₂, h₃⟩ := (hae.and (h.tax_eq.and h'.tax_eq)).exists
  rw [h₁] at h₂
  exact ⟨by linarith, hae⟩

/-- **The credit is at least the mean income.** -/
theorem IsIncomeTax.integral_le [IsFiniteMeasure μ] (hU : ∀ t, IsIncomeUtility (U t))
    (hw : Integrable w μ) (h : IsIncomeTax μ U w a c) : ∫ t, w t ∂μ ≤ μ.real univ * c := by
  have h₁ : ∫ t, 2 * a t ∂μ ≤ ∫ t, (w t + c) ∂μ := by
    refine integral_mono_ae (h.integrable.const_mul 2) (hw.add (integrable_const c)) ?_
    filter_upwards [h.nonneg, h.tax_eq] with t h₂ h₃
    have := (hU t).le_fearOfRuin h₂
    linarith
  rw [integral_const_mul, h.integral_eq, integral_add hw (integrable_const c), integral_const,
    smul_eq_mul] at h₁
  linarith

/-- The fear of ruin is a measurable function of the agent. -/
private theorem measurable_fearOfRuin (hU : ∀ t, IsIncomeUtility (U t))
    (hm : ∀ x, Measurable fun t => U t x) {x : ℝ} (hx : 0 ≤ x) :
    Measurable fun t => fearOfRuin (U t) x := by
  rcases hx.eq_or_lt with rfl | hx
  · simp only [fun t => (hU t).fearOfRuin_zero, measurable_const]
  · refine (hm x).div (measurable_of_tendsto_metrizable
      (f := fun (n : ℕ) t => ((1 : ℝ) / (n + 1))⁻¹ • (U t (x + 1 / (n + 1)) - U t x))
      (fun n => ((hm _).sub (hm _)).const_mul _) ?_)
    rw [tendsto_pi_nhds]
    intro t
    refine ((hU t).differentiableAt x hx).hasDerivAt.tendsto_slope_zero_right.comp ?_
    exact tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      .of_forall fun n => mem_Ioi.2 (by positivity)⟩

/-- **There is an income tax.** All incomes are integrable and not negative, and the utilities are a
measurable function of the agent.

Reference: Mertens, *Some Other Economic Applications of the Value* (2002), §3, the main result of
Aumann and Kurz (1977). We do not prove that this tax is the value of the game. -/
theorem exists_isIncomeTax [IsFiniteMeasure μ] (hU : ∀ t, IsIncomeUtility (U t))
    (hm : ∀ x, Measurable fun t => U t x) (hw : Integrable w μ) (hwm : Measurable w)
    (hw₀ : ∀ t, 0 ≤ w t) : ∃ a c, IsIncomeTax μ U w a c := by
  rcases eq_zero_or_neZero μ with rfl | hμ
  · exact ⟨fun _ => 0, 0, by simp, by simp, by simp, by simp⟩
  -- The net income of agent `t` if the income plus the credit is `m`.
  have hex (t : T) (m : ℝ) (hm : 0 ≤ m) : ∃ x, 0 ≤ x ∧ x + fearOfRuin (U t) x = m := by
    have h := intermediate_value_Icc hm (f := fun x => x + fearOfRuin (U t) x)
      (continuousOn_id.add ((hU t).continuousOn_fearOfRuin.mono Icc_subset_Ici_self))
    obtain ⟨x, hx, hxm⟩ := h ⟨by simpa [(hU t).fearOfRuin_zero] using hm, by
      have := (hU t).le_fearOfRuin hm
      linarith⟩
    exact ⟨x, hx.1, hxm⟩
  choose! X hX₀ hX using hex
  have hmono (t : T) {m m' : ℝ} (h₀ : 0 ≤ m) (hmm : m ≤ m') :
      0 ≤ X t m' - X t m ∧ X t m' - X t m ≤ (m' - m) / 2 := by
    have h₁ := hX t m h₀
    have h₂ := hX t m' (h₀.trans hmm)
    have hle : X t m ≤ X t m' := by
      by_contra! h
      have := (hU t).sub_le_fearOfRuin_sub (hX₀ t m' (h₀.trans hmm)) h.le
      linarith
    have := (hU t).sub_le_fearOfRuin_sub (hX₀ t m h₀) hle
    constructor <;> linarith
  have hXle (t : T) {m : ℝ} (h₀ : 0 ≤ m) : X t m ≤ m / 2 := by
    have := (hU t).le_fearOfRuin (hX₀ t m h₀)
    linarith [hX t m h₀]
  -- The net income is at most `b` if and only if the income is small.
  have hle_iff (t : T) {m b : ℝ} (h₀ : 0 ≤ m) (hb : 0 ≤ b) :
      X t m ≤ b ↔ m ≤ b + fearOfRuin (U t) b := by
    have h₁ := hX t m h₀
    constructor
    · intro h
      have := (hU t).sub_le_fearOfRuin_sub (hX₀ t m h₀) h
      linarith
    · intro h
      by_contra! hlt
      have := (hU t).sub_le_fearOfRuin_sub hb hlt.le
      linarith
  let g (c : ℝ) (t : T) : ℝ := X t (w t + max c 0)
  have hpos (c : ℝ) (t : T) : 0 ≤ w t + max c 0 := add_nonneg (hw₀ t) (le_max_right _ _)
  have hgm (c : ℝ) : Measurable (g c) := by
    refine measurable_of_Iic fun b => ?_
    by_cases hb : 0 ≤ b
    · have : g c ⁻¹' Iic b = {t | w t + max c 0 ≤ b + fearOfRuin (U t) b} := by
        ext t
        exact hle_iff t (hpos c t) hb
      rw [this]
      exact measurableSet_le (hwm.add_const _) ((measurable_fearOfRuin hU hm hb).const_add b)
    · convert MeasurableSet.empty
      ext t
      simpa using (not_le.1 hb).trans_le (hX₀ t _ (hpos c t))
  have hgi (c : ℝ) : Integrable (g c) μ := by
    refine ((hw.add (integrable_const (max c 0))).div_const 2).mono' (hgm c).aestronglyMeasurable
      (.of_forall fun t => ?_)
    rw [Real.norm_of_nonneg (hX₀ t _ (hpos c t))]
    exact hXle t (hpos c t)
  let F (c : ℝ) : ℝ := ∫ t, g c t ∂μ
  have hF : Continuous F := by
    refine LipschitzWith.continuous (K := (μ.real univ / 2).toNNReal)
      (LipschitzWith.of_le_add_mul _ fun c c' => ?_)
    rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq]
    have h : ∫ t, g c t ∂μ ≤ ∫ t, (g c' t + |c - c'| / 2) ∂μ := by
      refine integral_mono (hgi c) ((hgi c').add (integrable_const _)) fun t => ?_
      have h₁ : max c 0 - max c' 0 ≤ |c - c'| :=
        (le_abs_self _).trans (abs_max_sub_max_le_abs c c' 0)
      rcases le_total (max c' 0) (max c 0) with h | h
      · have := (hmono t (hpos c' t) (by linarith : w t + max c' 0 ≤ w t + max c 0)).2
        simp only [g]
        linarith
      · have := (hmono t (hpos c t) (by linarith : w t + max c 0 ≤ w t + max c' 0)).1
        have := abs_nonneg (c - c')
        simp only [g]
        linarith
    rw [integral_add (hgi c') (integrable_const _), integral_const, smul_eq_mul] at h
    linarith
  have hF₀ : F 0 ≤ ∫ t, w t ∂μ := by
    refine integral_mono (hgi 0) hw fun t => ?_
    have := hXle t (hpos 0 t)
    have := hw₀ t
    simp only [g, max_self, add_zero] at *
    linarith
  -- A large credit is more than enough.
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ∫ t, w t ∂μ ≤ F n := by
    have hlim : Tendsto (fun n : ℕ => ∫ t, min (g n t) (w t + 1) ∂μ) atTop
        (𝓝 (∫ t, (w t + 1) ∂μ)) := by
      refine tendsto_integral_of_dominated_convergence (fun t => w t + 1)
        (fun n => ((hgm n).min (hwm.add_const 1)).aestronglyMeasurable)
        (hw.add (integrable_const 1)) (fun n => .of_forall fun t => ?_) (.of_forall fun t => ?_)
      · rw [Real.norm_of_nonneg (le_min (hX₀ t _ (hpos n t)) (by linarith [hw₀ t]))]
        exact min_le_right _ _
      · refine tendsto_const_nhds.congr' ?_
        obtain ⟨k, hk⟩ := exists_nat_ge (w t + 1 + fearOfRuin (U t) (w t + 1))
        filter_upwards [eventually_ge_atTop k] with n hn
        refine (min_eq_right ?_).symm
        by_contra! hlt
        have h₁ := (hle_iff t (hpos n t) (by linarith [hw₀ t])).1 hlt.le
        have h₂ : (k : ℝ) ≤ n := by exact_mod_cast hn
        have h₃ := le_max_left (n : ℝ) 0
        have h₄ := hX t _ (hpos n t)
        have h₅ := (hU t).sub_le_fearOfRuin_sub (hX₀ t _ (hpos n t)) hlt.le
        have h₆ := hw₀ t
        simp only [g] at hlt h₅
        linarith
    have hlt : ∫ t, w t ∂μ < ∫ t, (w t + 1) ∂μ := by
      rw [integral_add hw (integrable_const 1), integral_const, smul_eq_mul, mul_one]
      have : 0 < μ.real univ := measureReal_univ_pos
      linarith
    obtain ⟨n, hn⟩ := (hlim.eventually_const_lt hlt).exists
    refine ⟨n, hn.le.trans (integral_mono ?_ (hgi n) fun t => min_le_left _ _)⟩
    exact (hgi n).inf (hw.add (integrable_const 1))
  obtain ⟨c, hc, hFc⟩ := intermediate_value_Icc n.cast_nonneg hF.continuousOn ⟨hF₀, hn⟩
  refine ⟨g c, c, .of_forall fun t => hX₀ t _ (hpos c t), hgi c, hFc, .of_forall fun t => ?_⟩
  have := hX t _ (hpos c t)
  simp only [g, max_eq_left hc.1] at this ⊢
  linarith

end Society

section Power

variable {α : ℝ}

/-- The power `x ^ α` is a utility of income for `0 < α ≤ 1`. -/
theorem isIncomeUtility_rpow (h₀ : 0 < α) (h₁ : α ≤ 1) : IsIncomeUtility fun x => x ^ α := by
  have hd (x : ℝ) (hx : 0 < x) : HasDerivAt (fun x => x ^ α) (α * x ^ (α - 1)) x :=
    Real.hasDerivAt_rpow_const (.inl hx.ne')
  refine ⟨Real.zero_rpow h₀.ne', Real.concaveOn_rpow h₀.le h₁, ?_,
    fun x hx => (hd x hx).differentiableAt, fun x hx => ?_, ?_⟩
  · exact (Real.continuous_rpow_const h₀.le).continuousOn
  · rw [(hd x hx).deriv]
    positivity
  · refine ContinuousOn.congr (f := fun x => α * x ^ (α - 1)) ?_ fun x hx => (hd x hx).deriv
    exact continuousOn_const.mul (continuousOn_id.rpow_const fun x hx => .inl (mem_Ioi.1 hx).ne')

/-- For the utility `x ^ α`, the fear of ruin is the wealth divided by `α`. -/
theorem fearOfRuin_rpow (h₀ : 0 < α) {x : ℝ} (hx : 0 ≤ x) :
    fearOfRuin (fun x => x ^ α) x = x / α := by
  rcases hx.eq_or_lt with rfl | hx
  · simp [fearOfRuin, Real.zero_rpow h₀.ne']
  · rw [fearOfRuin, (Real.hasDerivAt_rpow_const (.inl hx.ne')).deriv, Real.rpow_sub_one hx.ne']
    have : x ^ α ≠ 0 := (Real.rpow_pos_of_pos hx α).ne'
    field_simp

/-- **The tax for a power.** All agents have the utility `x ^ α`. Then each agent pays the part
`1 / (1 + α)` of the income, and the proceeds are shared equally. So the tax is larger if the agents
are more afraid of risks.

Reference: Mertens, *Some Other Economic Applications of the Value* (2002), §3, Example. -/
theorem isIncomeTax_rpow {T : Type*} [MeasurableSpace T] {μ : Measure T} [IsProbabilityMeasure μ]
    (h₀ : 0 < α) {w : T → ℝ} (hw : Integrable w μ) (hw₀ : ∀ t, 0 ≤ w t) :
    IsIncomeTax μ (fun _ x => x ^ α) w (fun t => w t - (w t - ∫ s, w s ∂μ) / (1 + α))
      ((∫ s, w s ∂μ) / α) := by
  have hm : 0 ≤ ∫ s, w s ∂μ := integral_nonneg hw₀
  have hα : 0 < 1 + α := by linarith
  have hnonneg (t : T) : 0 ≤ w t - (w t - ∫ s, w s ∂μ) / (1 + α) := by
    rw [sub_nonneg, div_le_iff₀ hα]
    nlinarith [hw₀ t, mul_nonneg (hw₀ t) h₀.le]
  have hi : Integrable (fun t => (w t - ∫ s, w s ∂μ) / (1 + α)) μ :=
    (hw.sub (integrable_const _)).div_const _
  refine ⟨.of_forall hnonneg, hw.sub hi, ?_, .of_forall fun t => ?_⟩
  · rw [integral_sub hw hi, integral_div, integral_sub hw (integrable_const _), integral_const]
    simp
  · rw [fearOfRuin_rpow h₀ (hnonneg t)]
    field_simp
    ring

end Power

end

end GameTheoryLib.IncomeTax
