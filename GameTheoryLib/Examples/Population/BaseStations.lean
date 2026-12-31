module

public import GameTheoryLib.MathlibExtras.WaterFilling
public import GameTheoryLib.Population.Tolls

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# The choice of a base station

Many users choose one of several base stations. All users have the same power `P`, and all gains are
one. Each station treats the other users as noise. If the share `x` of the `K` users is at the
station `s`, then each of them has the rate `log (1 + P / (σ s + K * x * P))`. Here `σ s` is the
noise.

There is exactly one equilibrium, and the shares of the users fill water over the noise of the
stations. In an example with two stations, all users choose the station with less noise. But the
total rate is higher if they divide equally. A toll for the better station leads to this state.
-/

namespace GameTheoryLib.Examples.BaseStations

@[expose] public section

open Convexity MathlibExtras PopulationGame

variable {B : Type*} {σ : B → ℝ} {K P : ℝ}

/-- The rate of a user at the station `s`, if the share `x` of all users is there.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), equation
(8.24), with the natural logarithm. -/
noncomputable def rate (σ : B → ℝ) (K P : ℝ) (s : B) (x : ℝ) : ℝ :=
  Real.log (1 + P / (σ s + K * x * P))

private theorem rate_le_rate_iff (hσ : ∀ s, 0 < σ s) (hK : 0 < K) (hP : 0 < P) {s t : B} {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    rate σ K P s x ≤ rate σ K P t y ↔ σ t / (K * P) + y ≤ σ s / (K * P) + x := by
  have h₁ : 0 < σ s + K * x * P := by have := hσ s; positivity
  have h₂ : 0 < σ t + K * y * P := by have := hσ t; positivity
  rw [rate, rate, Real.log_le_log_iff (by positivity) (by positivity), add_le_add_iff_left,
    div_le_div_iff_of_pos_left hP h₁ h₂, div_add' _ _ _ (by positivity),
    div_add' _ _ _ (by positivity), div_le_div_iff_of_pos_right (by positivity)]
  constructor <;> intro h <;> linarith

/-- The rate falls strictly with the share. -/
theorem strictAntiOn_rate (hσ : ∀ s, 0 < σ s) (hK : 0 < K) (hP : 0 < P) (s : B) :
    StrictAntiOn (rate σ K P s) (Set.Icc 0 1) := fun x hx y hy h => by
  rw [← not_le, rate_le_rate_iff hσ hK hP hx.1 hy.1]
  linarith

/-- The contribution of a station to the total rate is a concave function of its share. -/
theorem concaveOn_mul_rate (hσ : ∀ s, 0 < σ s) (hK : 0 < K) (hP : 0 < P) (s : B) :
    ConcaveOn ℝ (Set.Ici 0) fun x => x * rate σ K P s x := by
  have ha {x : ℝ} (hx : 0 ≤ x) : 0 < σ s + K * x * P := by have := hσ s; positivity
  have hd {x : ℝ} (hx : 0 ≤ x) (Q : ℝ) :
      HasDerivAt (fun x => σ s + K * x * P + Q) (K * P) x := by
    simpa using ((((hasDerivAt_id x).const_mul K).mul_const P).const_add (σ s)).add_const Q
  have hlog {x : ℝ} (hx : 0 ≤ x) : HasDerivAt
      (fun x => Real.log (σ s + K * x * P + P) - Real.log (σ s + K * x * P + 0))
      (K * P / (σ s + K * x * P + P) - K * P / (σ s + K * x * P + 0)) x :=
    ((hd hx P).log (by linarith [ha hx])).sub ((hd hx 0).log (by linarith [ha hx]))
  have hrate {x : ℝ} (hx : 0 ≤ x) : x * rate σ K P s x =
      x * (Real.log (σ s + K * x * P + P) - Real.log (σ s + K * x * P + 0)) := by
    have := ha hx
    rw [add_zero, rate, ← Real.log_div (by linarith) this.ne', add_div, div_self this.ne']
  refine ConcaveOn.congr (concaveOn_of_hasDerivWithinAt2_nonpos (convex_Ici 0)
    (f' := fun x => 1 * (Real.log (σ s + K * x * P + P) - Real.log (σ s + K * x * P + 0)) +
      x * (K * P / (σ s + K * x * P + P) - K * P / (σ s + K * x * P + 0)))
    (f'' := fun x => 1 * (K * P / (σ s + K * x * P + P) - K * P / (σ s + K * x * P + 0)) +
      (1 * (K * P / (σ s + K * x * P + P) - K * P / (σ s + K * x * P + 0)) +
      x * ((0 * (σ s + K * x * P + P) - K * P * (K * P)) / (σ s + K * x * P + P) ^ 2 -
        (0 * (σ s + K * x * P + 0) - K * P * (K * P)) / (σ s + K * x * P + 0) ^ 2)))
    (fun x hx => ((hasDerivAt_id x).mul (hlog hx)).continuousAt.continuousWithinAt)
    (fun x hx => ?_) (fun x hx => ?_) fun x hx => ?_) fun x hx => (hrate hx).symm
  · rw [interior_Ici, Set.mem_Ioi] at hx
    exact ((hasDerivAt_id x).mul (hlog hx.le)).hasDerivWithinAt
  · rw [interior_Ici, Set.mem_Ioi] at hx
    have h := ha hx.le
    exact (((hlog hx.le).const_mul 1).add ((hasDerivAt_id x).mul
      ((((hasDerivAt_const x (K * P)).div (hd hx.le P) (by linarith)).sub
        ((hasDerivAt_const x (K * P)).div (hd hx.le 0) (by linarith)))))).hasDerivWithinAt
  · rw [interior_Ici, Set.mem_Ioi] at hx
    have h := ha hx.le
    have h₁ : K * x * P < σ s + K * x * P := by linarith [hσ s]
    generalize σ s + K * x * P = a at h h₁
    have h₂ : 0 < a + P := by linarith
    have h₃ : 1 * (K * P / (a + P) - K * P / (a + 0)) + (1 * (K * P / (a + P) - K * P / (a + 0)) +
        x * ((0 * (a + P) - K * P * (K * P)) / (a + P) ^ 2 -
          (0 * (a + 0) - K * P * (K * P)) / (a + 0) ^ 2)) =
        -(K * P ^ 2 * (2 * a * (a + P) - K * x * P * (2 * a + P))) / (a ^ 2 * (a + P) ^ 2) := by
      rw [add_zero]
      field_simp
      ring
    rw [h₃]
    refine div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (mul_nonneg (by positivity) ?_))
      (by positivity)
    have := mul_le_mul_of_nonneg_right h₁.le (by positivity : 0 ≤ 2 * a + P)
    nlinarith [mul_pos h hP]

section Finite

variable [Finite B]

/-- **At the equilibrium, the shares fill water** over the noise of the stations. -/
theorem isNashEquilibrium_iff_waterFill (hσ : ∀ s, 0 < σ s) (hK : 0 < K) (hP : 0 < P)
    {x : StdSimplex ℝ B} : (loadGame (rate σ K P)).IsNashEquilibrium x ↔
      ∃ ν, ∀ s, x.weights s = waterFill (fun s => σ s / (K * P)) ν s := by
  let := Fintype.ofFinite B
  rw [isNashEquilibrium_iff_forall_mem_support]
  simp only [loadGame, rate_le_rate_iff hσ hK hP (x.weights_nonneg _) (x.weights_nonneg _),
    Finsupp.mem_support_iff, waterFill]
  constructor
  · intro h
    obtain ⟨a, ha⟩ : ∃ a, x.weights a ≠ 0 := by
      by_contra! h₀
      have := x.total_of_fintype
      simp [h₀] at this
    refine ⟨σ a / (K * P) + x.weights a, fun s => ?_⟩
    by_cases hs : x.weights s = 0
    · have := h a ha s
      rw [max_eq_right (by linarith), hs]
    · have h₁ := h a ha s
      have h₂ := h s hs a
      have h₃ := x.weights_nonneg s
      rw [max_eq_left (by linarith)]
      linarith
  · rintro ⟨ν, hν⟩ a ha b
    have h₁ := le_max_left (ν - σ b / (K * P)) 0
    rw [hν a] at ha ⊢
    rw [hν b]
    rcases max_choice (ν - σ a / (K * P)) 0 with h₂ | h₂
    · rw [h₂]
      linarith
    · exact absurd h₂ ha

/-- There is exactly one equilibrium. -/
theorem existsUnique_isNashEquilibrium [Nonempty B] (hσ : ∀ s, 0 < σ s) (hK : 0 < K)
    (hP : 0 < P) : ∃! x, (loadGame (rate σ K P)).IsNashEquilibrium x := by
  let := Fintype.ofFinite B
  obtain ⟨ν, hν, huniq⟩ := existsUnique_sum_waterFill_eq (fun s => σ s / (K * P)) one_pos
  refine ⟨⟨Finsupp.equivFunOnFinite.symm (waterFill (fun s => σ s / (K * P)) ν),
    fun s => waterFill_nonneg (fun s => σ s / (K * P)) ν s, ?_⟩, ?_, fun y hy => ?_⟩
  · rw [Finsupp.sum_fintype _ _ fun _ => rfl]
    exact hν
  · exact (isNashEquilibrium_iff_waterFill hσ hK hP).2 ⟨ν, fun s => rfl⟩
  · obtain ⟨μ, hμ⟩ := (isNashEquilibrium_iff_waterFill hσ hK hP).1 hy
    have : μ = ν := huniq μ (by
      rw [← y.total_of_fintype]
      exact Finset.sum_congr rfl fun s _ => (hμ s).symm)
    subst this
    exact StdSimplex.weights_inj.1 (Finsupp.ext hμ)

end Finite

variable [Fintype B]

/-- **The formula for the equilibrium.** If the numbers `1 / S + (1 / S) ∑ t, (σ t - σ s) / (K P)`
are not negative, where `S` is the number of stations, then they are the shares at the equilibrium.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), equation
(8.25). -/
theorem isNashEquilibrium_iff_formula (hσ : ∀ s, 0 < σ s) (hK : 0 < K) (hP : 0 < P)
    (h₀ : ∀ s, 0 ≤ 1 / Fintype.card B +
      1 / Fintype.card B * ∑ t, (σ t - σ s) / (K * P)) {x : StdSimplex ℝ B} :
    (loadGame (rate σ K P)).IsNashEquilibrium x ↔
      ∀ s, x.weights s = 1 / Fintype.card B +
        1 / Fintype.card B * ∑ t, (σ t - σ s) / (K * P) := by
  have hB : Nonempty B := by
    by_contra h
    rw [not_nonempty_iff] at h
    simpa using x.total_of_fintype
  have hcard : (0 : ℝ) < Fintype.card B := by exact_mod_cast Fintype.card_pos
  let ν := (1 + ∑ t, σ t / (K * P)) / Fintype.card B
  have hν (s : B) : 1 / Fintype.card B + 1 / Fintype.card B * ∑ t, (σ t - σ s) / (K * P) =
      ν - σ s / (K * P) := by
    simp only [sub_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ν]
    field_simp
    ring
  rw [isNashEquilibrium_iff_waterFill hσ hK hP]
  simp only [hν] at h₀ ⊢
  constructor
  · rintro ⟨μ, hμ⟩ s
    have h₁ : ∑ s, waterFill (fun s => σ s / (K * P)) μ s = 1 := by
      rw [← x.total_of_fintype]
      exact Finset.sum_congr rfl fun s _ => (hμ s).symm
    have h₂ : ∑ s, waterFill (fun s => σ s / (K * P)) ν s = 1 := by
      simp only [waterFill, max_eq_left (h₀ _), Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, ν]
      field_simp
      ring
    rw [hμ s, (existsUnique_sum_waterFill_eq _ one_pos).unique h₁ h₂, waterFill,
      max_eq_left (h₀ s)]
  · exact fun h => ⟨ν, fun s => by rw [h s, waterFill, max_eq_left (h₀ s)]⟩

omit [Fintype B] in
/-- **Equal noise.** If all stations have the same noise, then the equilibrium has the highest total
rate. All stations have the same number of users. -/
theorem welfare_le_of_equal_noise [Finite B] {σ₀ : ℝ} (hσ₀ : 0 < σ₀) (hσ : ∀ s, σ s = σ₀)
    (hK : 0 < K) (hP : 0 < P) {x : StdSimplex ℝ B}
    (hx : (loadGame (rate σ K P)).IsNashEquilibrium x) (y : StdSimplex ℝ B) :
    (loadGame (rate σ K P)).welfare y ≤ (loadGame (rate σ K P)).welfare x := by
  let := Fintype.ofFinite B
  have hB : Nonempty B := by
    by_contra h
    rw [not_nonempty_iff] at h
    simpa using x.total_of_fintype
  have hcard : (0 : ℝ) < Fintype.card B := by exact_mod_cast Fintype.card_pos
  have hpos (s : B) : 0 < σ s := by rw [hσ]; exact hσ₀
  have hx' : ∀ s, x.weights s = 1 / Fintype.card B := by
    simpa [hσ] using (isNashEquilibrium_iff_formula hpos hK hP (fun s => by simp [hσ])).1 hx
  have hr (s t : B) : rate σ K P s = rate σ K P t := by
    funext u
    rw [rate, rate, hσ, hσ]
  obtain ⟨s₀⟩ := hB
  have hJ := (concaveOn_mul_rate hpos hK hP s₀).le_map_sum (t := Finset.univ)
    (w := fun _ => 1 / (Fintype.card B : ℝ)) (p := y.weights) (fun _ _ => by positivity)
    (by simp [hcard.ne']) fun s _ => y.weights_nonneg s
  simp only [smul_eq_mul, ← Finset.mul_sum, y.total_of_fintype, mul_one] at hJ
  rw [mul_le_mul_iff_right₀ (by positivity)] at hJ
  simp only [welfare, groupPayoff_eq_sum, loadGame, hx', hr _ s₀, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  refine hJ.trans (le_of_eq ?_)
  field_simp

/-- The payoff of a user who wants to send `n` bits: the price `p` of the time that this takes, as a
cost.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), equations
(8.26) and (8.27), where all users have the same number of bits. -/
noncomputable def timePayoff (σ : B → ℝ) (K P n : ℝ) (p : ℝ → ℝ) (s : B) (x : ℝ) : ℝ :=
  -p (n / rate σ K P s x)

omit [Fintype B] in
private theorem rate_pos (hσ : ∀ s, 0 < σ s) (hK : 0 < K) (hP : 0 < P) (s : B) {x : ℝ}
    (hx : 0 ≤ x) : 0 < rate σ K P s x := by
  have := hσ s
  exact Real.log_pos (lt_add_of_pos_right _ (by positivity))

private theorem strictMonoOn_price {n : ℝ} (hn : 0 < n) {p : ℝ → ℝ}
    (hp : StrictMonoOn p (Set.Ioi 0)) : StrictMonoOn (fun r => -p (n / r)) (Set.Ioi 0) :=
  fun _ hr _ hs h => neg_lt_neg (hp (div_pos hn hs) (div_pos hn hr)
    (div_lt_div_of_pos_left hn hr h))

omit [Fintype B] in
/-- Without tolls, a price for the time does not change the equilibrium. -/
theorem isNashEquilibrium_timePayoff_iff (hσ : ∀ s, 0 < σ s) (hK : 0 < K) (hP : 0 < P) {n : ℝ}
    (hn : 0 < n) {p : ℝ → ℝ} (hp : StrictMonoOn p (Set.Ioi 0)) {x : StdSimplex ℝ B} :
    (loadGame (timePayoff σ K P n p)).IsNashEquilibrium x ↔
      (loadGame (rate σ K P)).IsNashEquilibrium x :=
  isNashEquilibrium_loadGame_comp_iff (strictMonoOn_price hn hp)
    fun s => rate_pos hσ hK hP s (x.weights_nonneg s)

omit [Fintype B] in
/-- **The tolls of the base stations.** Let `x` be the equilibrium without tolls, and let all
stations have users there. With the tolls `p (τ s x) - p (τ s z)`, the state `z` is the only
equilibrium. Here `τ s x` is the time that a user needs at the station `s`.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), equation
(8.28). -/
theorem isNashEquilibrium_tolls_iff [Finite B] (hσ : ∀ s, 0 < σ s) (hK : 0 < K) (hP : 0 < P)
    {n : ℝ} (hn : 0 < n) {p : ℝ → ℝ} (hp : StrictMonoOn p (Set.Ioi 0)) {x y z : StdSimplex ℝ B}
    (hx : (loadGame (rate σ K P)).IsNashEquilibrium x) (hpos : ∀ s, 0 < x.weights s) :
    (loadGame (withTolls (timePayoff σ K P n p) fun s =>
      -p (n / rate σ K P s (z.weights s)) + p (n / rate σ K P s (x.weights s)))).IsNashEquilibrium
        y ↔ y = z := by
  refine ((isNashEquilibrium_timePayoff_iff hσ hK hP hn hp).2 hx).withTolls_iff
    (fun s a ha b hb h => strictMonoOn_price hn hp (rate_pos hσ hK hP s hb.1)
      (rate_pos hσ hK hP s ha.1) (strictAntiOn_rate hσ hK hP s ha hb h))
    (fun s _ => Finsupp.mem_support_iff.2 (hpos s).ne') fun s => ?_
  simp only [sub_neg_eq_add]

/-! ### Two stations -/

/-- The noise of two stations. The second station is worse. -/
def noise : Fin 2 → ℝ := ![1, 3]

private theorem noise_pos : ∀ s, 0 < noise s := by simp [noise, Fin.forall_fin_two]

/-- Let `K * P = 2`. If all users are at the better station, then this is an equilibrium. -/
theorem isNashEquilibrium_single (hK : 0 < K) (hP : 0 < P) (hKP : K * P = 2) :
    (loadGame (rate noise K P)).IsNashEquilibrium (StdSimplex.single 0) := by
  refine (isNashEquilibrium_iff_waterFill noise_pos hK hP).2 ⟨3 / 2, fun s => ?_⟩
  rw [hKP]
  fin_cases s <;> simp [noise, waterFill]; norm_num

/-- The state in which each station has half of the users. -/
noncomputable def equalSplit : StdSimplex ℝ (Fin 2) :=
  ⟨Finsupp.equivFunOnFinite.symm fun _ => 1 / 2, fun s => by simp, by
    rw [Finsupp.sum_fintype _ _ fun _ => rfl]
    simp⟩

/-- **The equilibrium is not efficient.** If the users divide equally, then the total rate is higher
than in the equilibrium. -/
theorem welfare_single_lt (hP : 0 < P) (hKP : K * P = 2) :
    (loadGame (rate noise K P)).welfare (StdSimplex.single 0) <
      (loadGame (rate noise K P)).welfare equalSplit := by
  have h₁ : K * (1 / 2) * P = 1 := by linarith
  have h₂ : K * 1 * P = 2 := by linarith
  simp only [welfare, groupPayoff_eq_sum, loadGame, Fin.sum_univ_two, StdSimplex.weights_single,
    equalSplit, Finsupp.equivFunOnFinite_symm_apply_apply, rate, noise, h₁]
  simp only [Finsupp.single_eq_same, Matrix.cons_val_zero, Matrix.cons_val_one, h₂, ne_eq,
    one_ne_zero, not_false_eq_true, Finsupp.single_eq_of_ne, zero_mul, add_zero, one_mul]
  have h₃ : Real.log (1 + P / (1 + 2)) * 2 <
      Real.log (1 + P / (1 + 1)) + Real.log (1 + P / (3 + 1)) := by
    rw [← Real.log_mul (by positivity) (by positivity), mul_comm, ← Nat.cast_ofNat (n := 2),
      ← Real.log_pow]
    refine Real.log_lt_log (by positivity) ?_
    nlinarith [mul_pos hP hP]
  linarith

/-- A toll for the better station leads to the equal split. The toll is the difference of the two
rates there. The worse station is free. -/
theorem isNashEquilibrium_toll_iff (hK : 0 < K) (hP : 0 < P) (hKP : K * P = 2)
    {x : StdSimplex ℝ (Fin 2)} :
    (loadGame (withTolls (rate noise K P)
      ![Real.log (1 + P / 2) - Real.log (1 + P / 4), 0])).IsNashEquilibrium x ↔
        x = equalSplit := by
  have h₁ : K * (1 / 2) * P = 1 := by linarith
  refine isNashEquilibrium_withTolls_iff (k := Real.log (1 + P / 4))
    (strictAntiOn_rate noise_pos hK hP) ?_
  simp only [Fin.forall_fin_two, equalSplit, Finsupp.equivFunOnFinite_symm_apply_apply, rate, noise,
    h₁, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

end

end GameTheoryLib.Examples.BaseStations
