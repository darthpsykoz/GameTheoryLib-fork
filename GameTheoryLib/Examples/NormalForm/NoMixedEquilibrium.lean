module

public import GameTheoryLib.NormalForm.BetterReplySecure
public import GameTheoryLib.NormalForm.DiscontinuousMixed

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# A game without a mixed equilibrium

Two players choose numbers `x` and `y` from `0` to `1`. The first player loses one unit to the
second player if `x < y < x + 1 / 2`. There is a draw if `y = x` or `y = x + 1 / 2`. In all other
cases, the first player wins one unit. This is the game of Sion and Wolfe.

* The payoffs are bounded, and the game is better-reply secure.
* There is no equilibrium, also not in mixed strategies: the second player can hold the first one to
  `1 / 3` if the mixed strategy of the first player is known. But the first player can get more than
  `1 / 3` against each known mixed strategy of the second player.

So it is not enough for a mixed equilibrium that the game with pure strategies is better-reply
secure. The theorem in `DiscontinuousMixed` needs this for the game with mixed strategies.

Reference: Başar & Olsder, *Dynamic Noncooperative Game Theory* (1999), §4.3, which mentions the
game without the details.
-/

namespace GameTheoryLib.Examples.NoMixedEquilibrium

open Filter Function MeasureTheory Set Topology

/-- What the first player wins. -/
@[expose]
public noncomputable def win (x y : ℝ) : ℝ :=
  if x < y ∧ y < x + 1 / 2 then -1 else if y = x ∨ y = x + 1 / 2 then 0 else 1

/-- The game: player `0` gets `win`, and player `1` pays it. -/
@[expose]
public noncomputable def game : ConstrainedGame (Fin 2) (fun _ => ℝ) ℝ where
  actions _ := Icc 0 1
  payoff x i := if i = 0 then win (x 0) (x 1) else -win (x 0) (x 1)

private theorem win_cases (x y : ℝ) : win x y = -1 ∨ win x y = 0 ∨ win x y = 1 := by
  unfold win
  split_ifs <;> simp

private theorem win_eq_one {x y : ℝ} (h : y < x ∨ x + 1 / 2 < y) : win x y = 1 := by
  unfold win
  rw [ite_eq_right, ite_eq_right]
  · rintro (h' | h') <;> rcases h with h | h <;> linarith
  · rintro ⟨h₁, h₂⟩
    rcases h with h | h <;> linarith

private theorem win_eq_neg_one {x y : ℝ} (h₁ : x < y) (h₂ : y < x + 1 / 2) : win x y = -1 :=
  ite_eq_left ⟨h₁, h₂⟩

private theorem win_eq_zero {x y : ℝ} (h : y = x + 1 / 2) : win x y = 0 := by
  unfold win
  rw [ite_eq_right fun h' => h'.2.ne h, ite_eq_left (Or.inr h)]

private theorem abs_win_le (x y : ℝ) : |win x y| ≤ 1 := by
  rcases win_cases x y with h | h | h <;> simp [h]

/-- In pure strategies, the game is better-reply secure. -/
public theorem isBetterReplySecure : game.IsBetterReplySecure := by
  rintro x hx - v hv
  have hx₀ : x 0 ∈ Icc (0 : ℝ) 1 := hx 0 (mem_univ _)
  have hx₁ : x 1 ∈ Icc (0 : ℝ) 1 := hx 1 (mem_univ _)
  -- What one player wins, the other one loses.
  have hsum : v 0 + v 1 = 0 := by
    obtain ⟨l, _, _, h₂⟩ := ConstrainedGame.exists_filter_of_mem_closure hv
    have h := (((continuous_apply 0).tendsto v).comp h₂).add
      (((continuous_apply 1).tendsto v).comp h₂)
    refine tendsto_nhds_unique (h.congr fun y => ?_) (tendsto_const_nhds (x := (0 : ℝ)))
    simp [game]
  have hpos (r : ℝ) (i : Fin 2) (h : x i < r) :
      ∀ᶠ y in 𝓝[univ.pi game.actions] x, y i < r :=
    nhdsWithin_le_nhds (((continuous_apply i).tendsto x).eventually (eventually_lt_nhds h))
  have hneg (r : ℝ) (i : Fin 2) (h : r < x i) :
      ∀ᶠ y in 𝓝[univ.pi game.actions] x, r < y i :=
    nhdsWithin_le_nhds (((continuous_apply i).tendsto x).eventually (eventually_gt_nhds h))
  have hown₀ (y : Fin 2 → ℝ) (a : ℝ) : game.ownPayoff y 0 a = win a (y 1) := by
    simp [ConstrainedGame.ownPayoff, game]
  have hown₁ (y : Fin 2 → ℝ) (a : ℝ) : game.ownPayoff y 1 a = -win (y 0) a := by
    simp [ConstrainedGame.ownPayoff, game]
  by_cases hv₀ : v 0 < 1
  · -- The first player can always secure `1`.
    refine ⟨0, ?_⟩
    rcases hx₁.2.eq_or_lt with h | h
    · refine ⟨0, by simp [game], 1, hv₀, ?_⟩
      filter_upwards [hneg (1 / 2) 1 (by rw [h]; norm_num)] with y hy
      rw [hown₀, win_eq_one (Or.inr (by linarith))]
    · refine ⟨1, by simp [game], 1, hv₀, ?_⟩
      filter_upwards [hpos 1 1 h] with y hy
      rw [hown₀, win_eq_one (Or.inl hy)]
  · -- The second player can always secure `0`.
    refine ⟨1, ?_⟩
    have hv₁ : v 1 < 0 := by linarith
    rcases hx₀.2.eq_or_lt with h | h
    · refine ⟨1, by simp [game], 0, hv₁, ?_⟩
      filter_upwards [hneg (1 / 2) 0 (by rw [h]; norm_num), eventually_mem_nhdsWithin] with y hy hyA
      rw [hown₁]
      have hy₁ : y 0 ≤ 1 := (hyA 0 (mem_univ _)).2
      rcases hy₁.eq_or_lt with h' | h'
      · simp [win, h']
      · rw [win_eq_neg_one h' (by linarith)]
        norm_num
    · obtain ⟨b, hb₁, hb₂⟩ := exists_between (lt_min h (show x 0 < x 0 + 1 / 2 by linarith))
      have hb₃ := lt_min_iff.1 hb₂
      refine ⟨b, ⟨by linarith [hx₀.1], hb₃.1.le⟩, 0, hv₁, ?_⟩
      filter_upwards [hpos b 0 hb₁, hneg (b - 1 / 2) 0 (by linarith)] with y hy₁ hy₂
      rw [hown₁, win_eq_neg_one hy₁ (by linarith)]
      norm_num

section Mixed

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → ℝ}

private theorem measurable_win : Measurable (uncurry win) := by
  unfold uncurry win
  refine .ite ?_ measurable_const (.ite ?_ measurable_const measurable_const)
  · rw [ofPred_and]
    exact (measurableSet_lt (by fun_prop) (by fun_prop)).inter
      (measurableSet_lt (by fun_prop) (by fun_prop))
  · rw [ofPred_or]
    exact (measurableSet_eq_fun (by fun_prop) (by fun_prop)).union
      (measurableSet_eq_fun (by fun_prop) (by fun_prop))

private theorem integrable_win {f g : Ω → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Integrable (fun ω => win (f ω) (g ω)) P :=
  .of_bound (measurable_win.comp (hf.prodMk hg)).aestronglyMeasurable 1
    (.of_forall fun _ => abs_win_le _ _)

/-- Mass below `1 / 2` also lies below some number `t < 1 / 2`. -/
private theorem exists_lt_half (Z : Ω → ℝ) {r : ℝ} (hr : 0 ≤ r)
    (h : r < P.real {ω | Z ω < 1 / 2}) : ∃ t < 1 / 2, r < P.real {ω | Z ω < t} := by
  have hmono : Monotone fun n : ℕ => {ω | Z ω < 1 / 2 - 1 / ((n : ℝ) + 1)} := by
    intro m n hmn ω (hω : Z ω < _)
    have := Nat.one_div_le_one_div (α := ℝ) hmn
    exact hω.trans_le (by linarith)
  have hunion : ⋃ n : ℕ, {ω | Z ω < 1 / 2 - 1 / ((n : ℝ) + 1)} = {ω | Z ω < 1 / 2} := by
    ext ω
    simp only [mem_iUnion, mem_ofPred_eq]
    refine ⟨fun ⟨n, hn⟩ => hn.trans (by linarith [Nat.one_div_pos_of_nat (α := ℝ) (n := n)]),
      fun hω => ?_⟩
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hω)
    exact ⟨n, by linarith⟩
  have hlim := tendsto_measure_iUnion_atTop (μ := P) hmono
  rw [hunion] at hlim
  have h' : ENNReal.ofReal r < P {ω | Z ω < 1 / 2} :=
    (ENNReal.ofReal_lt_iff_lt_toReal hr (measure_ne_top _ _)).2 h
  obtain ⟨n, hn⟩ := (hlim.eventually (eventually_gt_nhds h')).exists
  exact ⟨_, by linarith [Nat.one_div_pos_of_nat (α := ℝ) (n := n)],
    (ENNReal.ofReal_lt_iff_lt_toReal hr (measure_ne_top _ _)).1 hn⟩

/-- A step function of `Z`. -/
private noncomputable def steps (a b s c t z : ℝ) : ℝ :=
  a + (if z < s then b else 0) + if z < t then c else 0

private theorem integral_steps (hZ : Measurable Z) (a b s c t : ℝ) :
    Integrable (fun ω => steps a b s c t (Z ω)) P ∧ ∫ ω, steps a b s c t (Z ω) ∂P =
      a + P.real {ω | Z ω < s} * b + P.real {ω | Z ω < t} * c := by
  have hA (t : ℝ) : MeasurableSet {ω | Z ω < t} := measurableSet_lt hZ measurable_const
  have h (b t : ℝ) : (fun ω => if Z ω < t then b else 0) =
      {ω | Z ω < t}.indicator fun _ => b := rfl
  have h₁ (b t : ℝ) : Integrable (fun ω => if Z ω < t then b else 0) P := by
    rw [h]
    exact (integrable_const b).indicator (hA t)
  have h₂ (b t : ℝ) : ∫ ω, (if Z ω < t then b else 0) ∂P = P.real {ω | Z ω < t} * b := by
    rw [h, integral_indicator_const _ (hA t), smul_eq_mul]
  have h₃ : Integrable (fun ω => a + if Z ω < s then b else 0) P :=
    (integrable_const a).add (h₁ b s)
  refine ⟨h₃.add (h₁ c t), ?_⟩
  unfold steps
  rw [integral_add h₃ (h₁ c t), integral_add (integrable_const a) (h₁ b s), h₂, h₂]
  simp

omit [IsProbabilityMeasure P] in
private theorem nonneg_of_mass (h01 : ∀ ω, Z ω ∈ Icc (0 : ℝ) 1) {r t : ℝ} (hr : 0 ≤ r)
    (h : r < P.real {ω | Z ω < t}) : 0 ≤ t := by
  by_contra! hneg
  have : {ω | Z ω < t} = ∅ :=
    eq_empty_of_forall_notMem fun ω (hω : Z ω < t) => by linarith [(h01 ω).1]
  rw [this, measureReal_empty] at h
  linarith

/-- Against each random choice `Z` of the first player, the second player has an answer such that
the first player wins at most `1 / 3` on average. -/
private theorem exists_le_third (hZ : Measurable Z) (h01 : ∀ ω, Z ω ∈ Icc (0 : ℝ) 1) :
    ∃ y ∈ Icc (0 : ℝ) 1, ∫ ω, win (Z ω) y ∂P ≤ 1 / 3 := by
  -- It is enough to compare with a step function.
  have key (y a b s c t : ℝ) (h : ∀ z ∈ Icc (0 : ℝ) 1, win z y ≤ steps a b s c t z) :
      ∫ ω, win (Z ω) y ∂P ≤ a + P.real {ω | Z ω < s} * b + P.real {ω | Z ω < t} * c :=
    (integral_mono (integrable_win hZ measurable_const) (integral_steps hZ a b s c t).1
      fun ω => h _ (h01 ω)).trans_eq (integral_steps hZ a b s c t).2
  rcases le_or_gt (P.real {ω | Z ω < 1 / 2}) (1 / 3) with h | h
  · refine ⟨1, by simp, (key 1 0 1 (1 / 2) 0 0 fun z hz => ?_).trans (by linarith)⟩
    rcases lt_trichotomy z (1 / 2) with h' | h' | h'
    · rw [win_eq_one (Or.inr (by linarith))]
      unfold steps
      split_ifs <;> linarith
    · rw [win_eq_zero (by linarith)]
      unfold steps
      split_ifs <;> linarith
    · have hw : win z 1 ≤ 0 := by
        rcases hz.2.eq_or_lt with h | h
        · simp [win, h]
        · rw [win_eq_neg_one h (by linarith)]
          norm_num
      unfold steps
      split_ifs <;> linarith
  · obtain ⟨t, ht, hlt⟩ := exists_lt_half Z (by norm_num) h
    refine ⟨t, ⟨nonneg_of_mass h01 (by norm_num) hlt, by linarith⟩,
      (key t 1 (-2) t 0 0 fun z hz => ?_).trans (by linarith)⟩
    unfold steps
    by_cases h' : z < t
    · rw [win_eq_neg_one h' (by linarith [hz.1])]
      split_ifs <;> linarith
    · have := (abs_le.1 (abs_win_le z t)).2
      split_ifs <;> linarith

/-- Against each random choice `Z` of the second player, the first player has an answer that wins
more than `1 / 3` on average. -/
private theorem exists_third_lt (hZ : Measurable Z) (h01 : ∀ ω, Z ω ∈ Icc (0 : ℝ) 1) :
    ∃ x ∈ Icc (0 : ℝ) 1, 1 / 3 < ∫ ω, win x (Z ω) ∂P := by
  have key (x a b s c t : ℝ) (h : ∀ z ∈ Icc (0 : ℝ) 1, steps a b s c t z ≤ win x z) :
      a + P.real {ω | Z ω < s} * b + P.real {ω | Z ω < t} * c ≤ ∫ ω, win x (Z ω) ∂P :=
    (integral_steps hZ a b s c t).2.symm.trans_le (integral_mono (integral_steps hZ a b s c t).1
      (integrable_win measurable_const hZ) fun ω => h _ (h01 ω))
  rcases lt_or_ge (1 / 3) (P.real {ω | Z ω < 1}) with h | h
  · refine ⟨1, by simp, lt_of_lt_of_le (by linarith) (key 1 0 1 1 0 0 fun z hz => ?_)⟩
    unfold steps
    rcases hz.2.eq_or_lt with h' | h'
    · simp [win, h']
    · rw [win_eq_one (Or.inl h')]
      split_ifs <;> linarith
  · rcases (measureReal_nonneg (μ := P) (s := {ω | Z ω < 1 / 2})).eq_or_lt with h₀ | h₀
    · refine ⟨0, by simp, lt_of_lt_of_le (by linarith)
        (key 0 1 (-1) 1 (-1) (1 / 2) fun z hz => ?_)⟩
      unfold steps
      rcases lt_trichotomy z (1 / 2) with h' | h' | h'
      · have := (abs_le.1 (abs_win_le 0 z)).1
        split_ifs <;> linarith
      · rw [win_eq_zero (by linarith)]
        split_ifs <;> linarith
      · rw [win_eq_one (Or.inr (by linarith))]
        split_ifs <;> linarith
    · obtain ⟨t, ht, hlt⟩ := exists_lt_half Z le_rfl h₀
      refine ⟨t, ⟨nonneg_of_mass h01 le_rfl hlt, by linarith⟩,
        lt_of_lt_of_le (by linarith) (key t 1 (-2) 1 2 t fun z hz => ?_)⟩
      unfold steps
      by_cases h' : z < t
      · rw [win_eq_one (Or.inl h')]
        split_ifs <;> linarith
      · rcases hz.2.eq_or_lt with h₁ | h₁
        · rw [win_eq_one (Or.inr (by linarith))]
          split_ifs <;> linarith
        · have := (abs_le.1 (abs_win_le t z)).1
          split_ifs <;> linarith

end Mixed

public section

instance (i : Fin 2) : TopologicalSpace (game.toStrategicGame.strategy i) :=
  inferInstanceAs (TopologicalSpace (Icc (0 : ℝ) 1))

instance (i : Fin 2) : MeasurableSpace (game.toStrategicGame.strategy i) :=
  inferInstanceAs (MeasurableSpace (Icc (0 : ℝ) 1))

instance (i : Fin 2) : BorelSpace (game.toStrategicGame.strategy i) :=
  inferInstanceAs (BorelSpace (Icc (0 : ℝ) 1))

instance (i : Fin 2) : CompactSpace (game.toStrategicGame.strategy i) :=
  inferInstanceAs (CompactSpace (Icc (0 : ℝ) 1))

instance (i : Fin 2) : TopologicalSpace.MetrizableSpace (game.toStrategicGame.strategy i) :=
  inferInstanceAs (TopologicalSpace.MetrizableSpace (Icc (0 : ℝ) 1))

instance (i : Fin 2) : Nonempty (game.toStrategicGame.strategy i) :=
  inferInstanceAs (Nonempty (Icc (0 : ℝ) 1))

/-- The payoffs are measurable. -/
theorem measurable_payoff (i : Fin 2) :
    Measurable fun a : game.toStrategicGame.Profile => game.toStrategicGame.payoff a i := by
  have h (j : Fin 2) : Measurable fun a : Fin 2 → Icc (0 : ℝ) 1 => (a j : ℝ) := by fun_prop
  have hw := measurable_win.comp ((h 0).prodMk (h 1))
  by_cases hi : i = 0
  · subst hi
    exact hw
  · obtain rfl : i = 1 := by omega
    exact hw.neg

/-- The payoffs are at most `1` and at least `-1`. -/
theorem abs_payoff_le (a : game.toStrategicGame.Profile) (i : Fin 2) :
    |game.toStrategicGame.payoff a i| ≤ 1 := by
  have h (x y : ℝ) : |if i = 0 then win x y else -win x y| ≤ 1 := by
    split_ifs
    · exact abs_win_le x y
    · exact (abs_neg _).trans_le (abs_win_le x y)
  exact h _ _

/-- **A game without a mixed equilibrium.** The game has no Nash equilibrium in mixed strategies.

Reference: Başar & Olsder, *Dynamic Noncooperative Game Theory* (1999), §4.3, after Sion & Wolfe,
*On a Game without a Value* (1957). -/
theorem not_isNashEquilibrium (μ : game.toStrategicGame.measureExtension.Profile) :
    ¬ game.toStrategicGame.measureExtension.IsNashEquilibrium μ := by
  intro hμ
  have h := (StrategicGame.isNashEquilibrium_measureExtension_iff measurable_payoff
    fun i => ⟨1, fun a => abs_payoff_le a i⟩).1 hμ
  let P : Measure (Fin 2 → Icc (0 : ℝ) 1) :=
    (ProbabilityMeasure.pi μ : Measure (∀ i, game.toStrategicGame.strategy i))
  have hP : IsProbabilityMeasure P := (ProbabilityMeasure.pi μ).2
  have hm (j : Fin 2) : Measurable fun a : Fin 2 → Icc (0 : ℝ) 1 => (a j : ℝ) := by fun_prop
  obtain ⟨y, hy, hy'⟩ := exists_le_third (P := P) (hm 0) fun ω => (ω 0).2
  obtain ⟨x, hx, hx'⟩ := exists_third_lt (P := P) (hm 1) fun ω => (ω 1).2
  let w : ℝ := ∫ a, win (a 0) (a 1) ∂P
  have h₀ : ∫ a, win x (a 1) ∂P ≤ w := h 0 ⟨x, hx⟩
  have h₁ : ∫ a, -win (a 0) y ∂P ≤ ∫ a, -win (a 0) (a 1) ∂P := h 1 ⟨y, hy⟩
  rw [integral_neg, integral_neg] at h₁
  linarith

/-- The game with mixed strategies is not better-reply secure. -/
theorem not_isMixedBetterReplySecure : ¬ game.toStrategicGame.IsMixedBetterReplySecure := by
  intro h
  obtain ⟨μ, hμ⟩ :=
    StrategicGame.exists_isNashEquilibrium_measureExtension_of_isMixedBetterReplySecure
      measurable_payoff abs_payoff_le h
  exact not_isNashEquilibrium μ hμ

end

end GameTheoryLib.Examples.NoMixedEquilibrium
