module

public import GameTheoryLib.NormalForm.Proper
public import GameTheoryLib.NormalForm.StrictlyPerfect
public import GameTheoryLib.Population.Essential

import GameTheoryLib.MathlibExtras.StdSimplex
import GameTheoryLib.Population.NormalForm
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Regular stable states are proper and strictly perfect

Let `p` be a regular state of random matching that resists all mutants. Look at the symmetric game
with two players. Then the profile in which both players use `p` is a strictly perfect equilibrium
(`ResistsMutants.isStrictlyPerfectEquilibrium`) and a proper equilibrium
(`ResistsMutants.isProperEquilibrium`).

The idea of the proof: choose small probabilities for all actions that `p` does not use. Then we can
adapt the other probabilities a little, such that all actions of `p` remain equally good. This is a
system of linear equations, and it has a solution because `p` resists all mutants.

Reference: Hammerstein & Selten, *Game Theory and Evolutionary Biology*, Handbook of Game Theory 2
(1994), ch. 28, §3.4, Result 6. There is no proof in the text.
-/

namespace GameTheoryLib.PopulationGame

public section

open Convexity Filter MathlibExtras StrategicGame
open scoped Topology

universe w

variable {A : Type w} {u : A → A → ℝ} {p : StdSimplex ℝ A}

/-- Choose a change `e` of the probabilities of the unused actions. Then there is a change of all
probabilities such that the actions of `p` remain equally good. -/
private theorem exists_change [Fintype A] (hp : (matching u).ResistsMutants p) (e : A → ℝ) :
    ∃ z : A → ℝ, (∀ a, p.weights a = 0 → z a = e a) ∧ ∑ a, z a = 0 ∧
      ∃ c, ∀ a, p.weights a ≠ 0 → ∑ b, u a b * z b = c := by
  classical
  let L : ((A → ℝ) × ℝ) →ₗ[ℝ] ((A → ℝ) × ℝ) :=
    { toFun := fun q => (fun a => if p.weights a = 0 then q.1 a else ∑ b, u a b * q.1 b - q.2,
        ∑ a, q.1 a)
      map_add' := fun q r => by
        refine Prod.ext (funext fun a => ?_) (by simp [Finset.sum_add_distrib])
        by_cases ha : p.weights a = 0
        · simp [ha]
        · simp only [Prod.fst_add, Pi.add_apply, Prod.snd_add, ite_eq_right ha, mul_add,
            Finset.sum_add_distrib]
          ring
      map_smul' := fun c q => by
        refine Prod.ext (funext fun a => ?_) (by simp [Finset.mul_sum])
        by_cases ha : p.weights a = 0
        · simp [ha]
        · simp only [Prod.smul_fst, Pi.smul_apply, Prod.smul_snd, ite_eq_right ha, smul_eq_mul,
            mul_left_comm _ c, ← Finset.mul_sum, RingHom.id_apply]
          ring }
  have hL₁ (q : (A → ℝ) × ℝ) {a : A} (ha : p.weights a = 0) : (L q).1 a = q.1 a := ite_eq_left ha
  have hL₂ (q : (A → ℝ) × ℝ) {a : A} (ha : p.weights a ≠ 0) :
      (L q).1 a = ∑ b, u a b * q.1 b - q.2 := ite_eq_right ha
  have hinj : Function.Injective L := by
    refine (injective_iff_map_eq_zero L).2 fun q hq => ?_
    have hzero (a : A) (ha : p.weights a = 0) : q.1 a = 0 := by
      rw [← hL₁ q ha, hq]
      rfl
    have hbest (a : A) (ha : p.weights a ≠ 0) : ∑ b, u a b * q.1 b = q.2 := by
      have := hL₂ q ha
      rw [hq] at this
      exact (sub_eq_zero.1 this.symm)
    have hsum : ∑ a, q.1 a = 0 := congrArg Prod.snd hq
    have hq₁ : q.1 = 0 := by
      by_contra hne
      refine (hp.sum_mul_lt_zero hzero hsum hne).ne ?_
      calc ∑ a, ∑ b, q.1 a * u a b * q.1 b = ∑ a, q.1 a * q.2 := by
            refine Finset.sum_congr rfl fun a _ => ?_
            simp only [mul_assoc, ← Finset.mul_sum]
            by_cases ha : p.weights a = 0
            · rw [hzero a ha, zero_mul, zero_mul]
            · rw [hbest a ha]
        _ = 0 := by rw [← Finset.sum_mul, hsum, zero_mul]
    obtain ⟨a, ha⟩ := Finsupp.support_nonempty_iff.2 p.weights_ne_zero
    refine Prod.ext hq₁ ?_
    rw [← hbest a (Finsupp.mem_support_iff.1 ha), hq₁]
    simp
  obtain ⟨q, hq⟩ := LinearMap.injective_iff_surjective.1 hinj
    (fun a => if p.weights a = 0 then e a else 0, 0)
  refine ⟨q.1, fun a ha => ?_, congrArg Prod.snd hq, q.2, fun a ha => ?_⟩
  · rw [← hL₁ q ha, hq]
    exact ite_eq_left ha
  · have := hL₂ q ha
    rw [hq] at this
    exact sub_eq_zero.1 (this.symm.trans (ite_eq_right ha))

/-- Close to a regular equilibrium, all actions in use are better than all other actions. -/
private theorem exists_forall_payoff_lt [Finite A] (hp : (matching u).IsNashEquilibrium p)
    (hreg : IsRegular u p) : ∃ η > 0, ∀ x : StdSimplex ℝ A,
      (∀ a, |x.weights a - p.weights a| < η) → ∀ a b, p.weights a = 0 → p.weights b ≠ 0 →
        (matching u).payoff x a < (matching u).payoff x b := by
  have := Fintype.ofFinite A
  have h : ∀ᶠ x in 𝓝 p, ∀ a b, p.weights a = 0 → p.weights b ≠ 0 →
      (matching u).payoff x a < (matching u).payoff x b := by
    refine eventually_all.2 fun a => eventually_all.2 fun b => ?_
    by_cases ha : p.weights a = 0
    · by_cases hb : p.weights b = 0
      · exact .of_forall fun _ _ h => absurd hb h
      · have h₁ : (matching u).payoff p a < (matching u).payoff p b := by
          rw [hp.payoff_eq (Finsupp.mem_support_iff.2 hb)]
          exact (isNashEquilibrium_iff_forall_payoff_le.1 hp a).lt_of_ne fun h => hreg a h ha
        exact ((continuous_payoff_matching u a).tendsto p |>.eventually_lt
          ((continuous_payoff_matching u b).tendsto p) h₁).mono fun _ h _ _ => h
    · exact .of_forall fun _ h => absurd h ha
  rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ A).nhds_eq_comap] at h
  obtain ⟨η, hη, h⟩ := (Metric.nhds_basis_ball.comap _).eventually_iff.1 h
  refine ⟨η, hη, fun x hx => h ((dist_pi_lt_iff hη).2 fun a => ?_)⟩
  rw [Real.dist_eq]
  exact hx a

/-- All probabilities that are not zero are at least `2 * m`. -/
private theorem exists_two_mul_le_weights (p : StdSimplex ℝ A) :
    ∃ m > 0, ∀ a, p.weights a ≠ 0 → 2 * m ≤ p.weights a := by
  obtain ⟨a, ha, h⟩ := p.weights.support.exists_min_image p.weights
    (Finsupp.support_nonempty_iff.2 p.weights_ne_zero)
  exact ⟨p.weights a / 2, half_pos ((p.weights_nonneg a).lt_of_ne'
    (Finsupp.mem_support_iff.1 ha)), fun b hb => by
      rw [mul_div_cancel₀ _ two_ne_zero]
      exact h b (Finsupp.mem_support_iff.2 hb)⟩

/-- There are directions `T b`, one for each action `b`, such that the following holds. Move from
`p` a little in these directions. Then the length `w b` of the move is the new probability of each
unused action `b`. The actions of `p` remain equally good, and all other actions are worse. -/
private theorem exists_directions [Fintype A] (hp : (matching u).ResistsMutants p)
    (hreg : IsRegular u p) : ∃ T : A → A → ℝ, ∀ η > 0, ∃ δ > 0, ∀ w : A → ℝ, (∀ b, 0 ≤ w b) →
      (∀ b, w b ≤ δ) → ∃ x : StdSimplex ℝ A,
        (∀ a, x.weights a = p.weights a + ∑ b, w b * T b a) ∧
        (∀ a, |x.weights a - p.weights a| < η) ∧
        (∀ a, p.weights a = 0 → x.weights a = w a) ∧
        (∀ a b, p.weights a ≠ 0 → p.weights b ≠ 0 →
          (matching u).payoff x a = (matching u).payoff x b) ∧
        ∀ a b, p.weights a = 0 → p.weights b ≠ 0 →
          (matching u).payoff x a < (matching u).payoff x b := by
  classical
  have hN := (resistsMutants_matching_iff.1 hp).1
  choose T hT hsum c hc using fun b => exists_change hp (Pi.single b 1)
  obtain ⟨η₀, hη₀, hlt⟩ := exists_forall_payoff_lt hN hreg
  obtain ⟨m, hm, hpm⟩ := exists_two_mul_le_weights p
  refine ⟨T, fun η hη => ?_⟩
  set M := ∑ b, ∑ a, |T b a| with hM
  have hM₀ : 0 ≤ M := Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun a _ => abs_nonneg _
  set r := min η (min η₀ m) with hr
  have hr₀ : 0 < r := lt_min hη (lt_min hη₀ hm)
  refine ⟨r / (M + 1), by positivity, fun w hw₀ hw => ?_⟩
  have hsmall (a : A) : |∑ b, w b * T b a| < r := by
    calc |∑ b, w b * T b a| ≤ ∑ b, |w b * T b a| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ b, r / (M + 1) * ∑ a, |T b a| := by
          refine Finset.sum_le_sum fun b _ => ?_
          rw [abs_mul, abs_of_nonneg (hw₀ b)]
          exact mul_le_mul (hw b) (Finset.single_le_sum (f := fun a => |T b a|)
            (fun a _ => abs_nonneg _) (Finset.mem_univ a)) (abs_nonneg _) (by positivity)
      _ = r * (M / (M + 1)) := by
          rw [← Finset.mul_sum]
          ring
      _ < r := mul_lt_of_lt_one_right hr₀ ((div_lt_one (by positivity)).2 (lt_add_one M))
  have hout (a : A) (ha : p.weights a = 0) : ∑ b, w b * T b a = w a := by
    simp [hT _ a ha, Pi.single_apply]
  let x : StdSimplex ℝ A :=
    { weights := Finsupp.equivFunOnFinite.symm fun a => p.weights a + ∑ b, w b * T b a
      nonneg := fun a => by
        change 0 ≤ p.weights a + ∑ b, w b * T b a
        by_cases ha : p.weights a = 0
        · rw [ha, hout a ha, zero_add]
          exact hw₀ a
        · have h₁ := (abs_lt.1 (hsmall a)).1
          have h₂ := hpm a ha
          have h₃ : r ≤ m := (min_le_right _ _).trans (min_le_right _ _)
          linarith
      total := by
        rw [Finsupp.sum_fintype _ _ fun _ => rfl]
        change ∑ a, (p.weights a + ∑ b, w b * T b a) = 1
        rw [Finset.sum_add_distrib, p.total_of_fintype, Finset.sum_comm]
        simp only [← Finset.mul_sum, hsum, mul_zero, Finset.sum_const_zero, add_zero] }
  have hx (a : A) : x.weights a = p.weights a + ∑ b, w b * T b a := rfl
  have hdist (a : A) : |x.weights a - p.weights a| < r := by
    rw [hx, add_sub_cancel_left]
    exact hsmall a
  have hpay (a : A) (ha : p.weights a ≠ 0) :
      (matching u).payoff x a = (matching u).groupPayoff p p + ∑ b, w b * c b := by
    rw [← hN.payoff_eq (Finsupp.mem_support_iff.2 ha)]
    simp only [matching, iConvexComb_eq_univ_sum, hx, add_mul, Finset.sum_add_distrib]
    congr 1
    simp only [Finset.sum_mul, ← hc _ a ha, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun d _ => by ring
  exact ⟨x, hx, fun a => (hdist a).trans_le (min_le_left _ _),
    fun a ha => by rw [hx, ha, hout a ha, zero_add], fun a b ha hb => by rw [hpay a ha, hpay b hb],
    hlt x fun a => (hdist a).trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩

/-- The payoffs of the actions in the symmetric game with two players. -/
private theorem expectedPayoff_deviate {x y : StdSimplex ℝ A}
    {μ : (TwoPlayerGame.mk u fun a b => u b a).toStrategicGame.mixedExtension.Profile}
    (hx : μ .row = x) (hy : μ .col = y) :
    (∀ a : A, (TwoPlayerGame.mk u fun a b => u b a).toStrategicGame.expectedPayoff
      (deviate μ .row (.single a)) .row = (matching u).payoff y a) ∧
    ∀ a : A, (TwoPlayerGame.mk u fun a b => u b a).toStrategicGame.expectedPayoff
      (deviate μ .col (.single a)) .col = (matching u).payoff x a := by
  subst hx hy
  exact ⟨fun a => TwoPlayerGame.expectedPayoff_deviate_row _ μ a,
    fun a => TwoPlayerGame.expectedPayoff_deviate_col _ μ a⟩

variable [Finite A]

/-- **Regular stable states are strictly perfect.** Let `p` be regular and resist all mutants. Then
the profile in which both players use `p` is a strictly perfect equilibrium of the symmetric game.

Reference: Hammerstein & Selten, *Game Theory and Evolutionary Biology* (1994), Result 6. -/
theorem ResistsMutants.isStrictlyPerfectEquilibrium (hp : (matching u).ResistsMutants p)
    (hreg : IsRegular u p) :
    (TwoPlayerGame.mk u fun a b => u b a).toStrategicGame.IsStrictlyPerfectEquilibrium
      (fun | .row => p | .col => p) := by
  have := Fintype.ofFinite A
  have (i : TwoPlayer) : Finite
      ((TwoPlayerGame.mk u fun a b => u b a).toStrategicGame.strategy i) := by
    cases i <;> exact inferInstanceAs (Finite A)
  obtain ⟨T, hT⟩ := exists_directions hp hreg
  obtain ⟨m, hm, hpm⟩ := exists_two_mul_le_weights p
  intro η hη
  obtain ⟨δ, hδ, h⟩ := hT (min η m) (lt_min hη hm)
  refine ⟨min δ m, lt_min hδ hm, fun ε hε₀ hε => ?_⟩
  obtain ⟨x, -, hx, hx₀, hxS, hxlt⟩ := h (ε .row) (fun b => (hε₀ .row b).le)
    fun b => (hε .row b).le.trans (min_le_left _ _)
  obtain ⟨y, -, hy, hy₀, hyS, hylt⟩ := h (ε .col) (fun b => (hε₀ .col b).le)
    fun b => (hε .col b).le.trans (min_le_left _ _)
  have hmin {z : StdSimplex ℝ A} {e : A → ℝ} (hz : ∀ a, |z.weights a - p.weights a| < min η m)
      (hz₀ : ∀ a, p.weights a = 0 → z.weights a = e a) (he : ∀ a, e a < min δ m) (a : A) :
      e a ≤ z.weights a := by
    by_cases ha : p.weights a = 0
    · exact (hz₀ a ha).ge
    · have h₁ := (abs_lt.1 ((hz a).trans_le (min_le_right _ _))).1
      have h₂ := hpm a ha
      have h₃ := (he a).trans_le (min_le_right _ _)
      linarith
  have hworse {z z' : StdSimplex ℝ A} {e : A → ℝ}
      (hS : ∀ a b, p.weights a ≠ 0 → p.weights b ≠ 0 →
        (matching u).payoff z a = (matching u).payoff z b)
      (hlt : ∀ a b, p.weights a = 0 → p.weights b ≠ 0 →
        (matching u).payoff z a < (matching u).payoff z b)
      (h₀ : ∀ a, p.weights a = 0 → z'.weights a = e a) (a b : A)
      (hab : (matching u).payoff z a < (matching u).payoff z b) : z'.weights a = e a := by
    by_cases ha : p.weights a = 0
    · exact h₀ a ha
    · by_cases hb : p.weights b = 0
      · exact absurd (hlt b a hb ha) hab.not_gt
      · exact absurd (hS a b ha hb) hab.ne
  let ν : (TwoPlayerGame.mk u fun a b => u b a).toStrategicGame.mixedExtension.Profile :=
    fun | .row => x | .col => y
  have hpay := expectedPayoff_deviate (μ := ν) (x := x) (y := y) rfl rfl
  refine ⟨ν, (isPerturbedEquilibrium_iff (fun i a => (hε₀ i a).le) ?_).2
    ?_, ?_⟩
  · rintro (_ | _) a
    · exact hmin hx hx₀ (hε .row) a
    · exact hmin hy hy₀ (hε .col) a
  · rintro (_ | _) a b hab
    · exact hworse hyS hylt hx₀ a b ((hpay.1 a).symm.trans_lt (hab.trans_eq (hpay.1 b)))
    · exact hworse hxS hxlt hy₀ a b ((hpay.2 a).symm.trans_lt (hab.trans_eq (hpay.2 b)))
  · rintro (_ | _) a
    · exact (hx a).trans_le (min_le_left _ _)
    · exact (hy a).trans_le (min_le_left _ _)

/-- **Regular stable states are proper.** Let `p` be regular and resist all mutants. Then the
profile in which both players use `p` is a proper equilibrium of the symmetric game.

Reference: Hammerstein & Selten, *Game Theory and Evolutionary Biology* (1994), Result 6. -/
theorem ResistsMutants.isProperEquilibrium (hp : (matching u).ResistsMutants p)
    (hreg : IsRegular u p) :
    (TwoPlayerGame.mk u fun a b => u b a).toStrategicGame.IsProperEquilibrium
      (fun | .row => p | .col => p) := by
  have := Fintype.ofFinite A
  have : Nonempty A := p.nonempty
  obtain ⟨T, hT⟩ := exists_directions hp hreg
  obtain ⟨m, hm, hpm⟩ := exists_two_mul_le_weights p
  suffices h : ∀ ε > 0, ∃ ν, (TwoPlayerGame.mk u fun a b => u b a).toStrategicGame.IsEpsilonProper
      ε ν ∧ ∀ i a, |(ν i).weights a - ((fun | .row => p | .col => p :
        (TwoPlayerGame.mk u fun a b => u b a).toStrategicGame.mixedExtension.Profile) i).weights a|
          < ε by
    choose ν hν hclose using fun k : ℕ => h (1 / ((k : ℝ) + 1)) (by positivity)
    refine ⟨fun k => 1 / ((k : ℝ) + 1), ν, fun k => by positivity,
      tendsto_one_div_add_atTop_nhds_zero_nat, hν, fun i a => ?_⟩
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun k => ?_)
      tendsto_one_div_add_atTop_nhds_zero_nat)
    rw [Real.dist_eq]
    exact (hclose k i a).le
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := hT (min ε m) (lt_min hε hm)
  set r := min δ (ε * m) with hr
  have hr₀ : 0 < r := lt_min hδ (mul_pos hε hm)
  -- In a new game, a player only chooses the probabilities of the actions that `p` does not use.
  -- The number `P a b` is the payoff of `a` if the opponent moves in the direction of `b`.
  let P (a b : A) : ℝ := ∑ c, (p.weights c + r * T b c) * u a c
  let H := (TwoPlayerGame.mk P fun a b => P b a).toStrategicGame
  have : ∀ i, Finite (H.strategy i) := by rintro (_ | _) <;> exact inferInstanceAs (Finite A)
  have : ∀ i, Nonempty (H.strategy i) := by rintro (_ | _) <;> exact inferInstanceAs (Nonempty A)
  obtain ⟨μ, hμ₀, hμ⟩ := H.exists_isEpsilonProper hε
  have hstate (q : StdSimplex ℝ A) := h (fun b => r * q.weights b)
    (fun b => mul_nonneg hr₀.le (q.weights_nonneg b)) fun b =>
      (mul_le_of_le_one_right hr₀.le (q.weights_apply_le_one b)).trans (min_le_left _ _)
  choose X hX hXp hX₀ hXS hXlt using hstate
  have hpayX (q : StdSimplex ℝ A) (a : A) :
      (matching u).payoff (X q) a = q.iConvexComb (P a) := by
    simp only [matching, iConvexComb_eq_univ_sum, hX, P, add_mul, Finset.sum_add_distrib, mul_add,
      Finset.mul_sum, Finset.sum_mul]
    congr 1
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [← Finset.sum_mul, q.total_of_fintype, one_mul]
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by ring
  have hXm (q : StdSimplex ℝ A) (b : A) (hb : p.weights b ≠ 0) : m < (X q).weights b := by
    have h₁ := (abs_lt.1 ((hXp q b).trans_le (min_le_right _ _))).1
    have h₂ := hpm b hb
    linarith
  have hpos (q : StdSimplex ℝ A) (hq : ∀ a, 0 < q.weights a) (a : A) : 0 < (X q).weights a := by
    by_cases ha : p.weights a = 0
    · rw [hX₀ q a ha]
      exact mul_pos hr₀ (hq a)
    · exact hm.trans (hXm q a ha)
  have hworse (q q' : StdSimplex ℝ A)
      (hq : ∀ a b, q'.iConvexComb (P a) < q'.iConvexComb (P b) → q.weights a ≤ ε * q.weights b)
      (a b : A) (hab : (matching u).payoff (X q') a < (matching u).payoff (X q') b) :
      (X q).weights a ≤ ε * (X q).weights b := by
    by_cases ha : p.weights a = 0
    · rw [hX₀ q a ha]
      by_cases hb : p.weights b = 0
      · rw [hX₀ q b hb, mul_left_comm]
        rw [hpayX, hpayX] at hab
        exact mul_le_mul_of_nonneg_left (hq a b hab) hr₀.le
      · exact (mul_le_of_le_one_right hr₀.le (q.weights_apply_le_one a)).trans
          ((min_le_right _ _).trans (mul_le_mul_of_nonneg_left (hXm q b hb).le hε.le))
    · by_cases hb : p.weights b = 0
      · exact absurd (hXlt q' b a hb ha) hab.not_gt
      · exact absurd (hXS q' a b ha hb) hab.ne
  let ν : (TwoPlayerGame.mk u fun a b => u b a).toStrategicGame.mixedExtension.Profile :=
    fun | .row => X (μ .row) | .col => X (μ .col)
  have hpay := expectedPayoff_deviate (μ := ν) (x := X (μ .row)) (y := X (μ .col)) rfl rfl
  refine ⟨ν, ⟨?_, ?_⟩, ?_⟩
  · rintro (_ | _) a
    · exact hpos _ (hμ₀ .row) a
    · exact hpos _ (hμ₀ .col) a
  · rintro (_ | _) a b hab
    · refine hworse _ _ (fun a b hab => hμ .row a b ?_) a b
        ((hpay.1 a).symm.trans_lt (hab.trans_eq (hpay.1 b)))
      exact (TwoPlayerGame.expectedPayoff_deviate_row _ μ a).trans_lt
        (hab.trans_eq (TwoPlayerGame.expectedPayoff_deviate_row _ μ b).symm)
    · refine hworse _ _ (fun a b hab => hμ .col a b ?_) a b
        ((hpay.2 a).symm.trans_lt (hab.trans_eq (hpay.2 b)))
      exact (TwoPlayerGame.expectedPayoff_deviate_col _ μ a).trans_lt
        (hab.trans_eq (TwoPlayerGame.expectedPayoff_deviate_col _ μ b).symm)
  · rintro (_ | _) a
    · exact (hXp _ a).trans_le (min_le_left _ _)
    · exact (hXp _ a).trans_le (min_le_left _ _)

end

end GameTheoryLib.PopulationGame
