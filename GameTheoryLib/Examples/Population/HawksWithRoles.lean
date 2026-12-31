module

public import GameTheoryLib.Population.Roles

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Hawks and doves with roles

Two animals fight over an object with the value `v`. A dove gives way to a hawk, and two doves share
the object. Two hawks fight until one of them is injured, which costs `c > v`.

Suppose first that one animal is the owner and the other is the intruder. Then there are exactly two
evolutionarily stable behaviors. Either owners fight and intruders give way, or the other way
around. The roles do not change the payoffs, but they decide the conflict.

Now suppose that both animals see the same weather, and the value depends on the weather. There is
exactly one evolutionarily stable behavior. In each weather, the share of hawks is `v / c`. But no
mixture of complete plans resists all mutants, because many mixtures lead to this behavior.

Reference: Hammerstein & Selten, *Game Theory and Evolutionary Biology*, Handbook of Game Theory 2
(1994), ch. 28, §§3.2 and 6.
-/

namespace GameTheoryLib.Examples.HawksWithRoles

public section

open Convexity MathlibExtras AsymmetricConflict PopulationGame

/-- The payoff of an animal. The choice `0` is dove and the choice `1` is hawk. -/
@[expose] noncomputable def fitness (v c : ℝ) : Fin 2 → Fin 2 → ℝ :=
  ![![v / 2, 0], ![v, (v - c) / 2]]

/-! ## Owners and intruders -/

/-- An owner and an intruder meet. The owner is the first player. -/
@[expose] noncomputable def territory (v c : ℝ) : TwoPlayerGame (Fin 2) (Fin 2) ℝ where
  payoff₁ a b := fitness v c a b
  payoff₂ a b := fitness v c b a

/-- The conflict between owners and intruders. The left role is the owner. -/
@[expose] noncomputable def ownership (v c : ℝ) :
    AsymmetricConflict (Unit ⊕ Unit) (Sum.elim (fun _ => Fin 2) fun _ => Fin 2) :=
  ofGames (fun _ => 1) (fun _ => zero_le_one) (by simp) fun _ => territory v c

/-- There are exactly two evolutionarily stable behaviors. Either the owner is the hawk and the
intruder is the dove, or the other way around. -/
theorem isEvolutionarilyStable_ownership_iff {v c : ℝ} (hv : 0 < v) (hvc : v < c)
    {b : ∀ r, StdSimplex ℝ (Sum.elim (fun _ : Unit => Fin 2) (fun _ : Unit => Fin 2) r)} :
    (ownership v c).IsEvolutionarilyStable b ↔
      (b = fun | .inl _ => .single (1 : Fin 2) | .inr _ => .single (0 : Fin 2)) ∨
        b = fun | .inl _ => .single (0 : Fin 2) | .inr _ => .single (1 : Fin 2) := by
  have hstrict (f g : Fin 2) : (territory v c).toStrategicGame.IsStrictNashEquilibrium
      (fun | .row => f | .col => g) ↔ f ≠ g := by
    have h : (territory v c).toStrategicGame.IsStrictNashEquilibrium
        (fun | .row => f | .col => g) ↔ (∀ a, a ≠ f → fitness v c a g < fitness v c f g) ∧
          ∀ a, a ≠ g → fitness v c a f < fitness v c g f :=
      ⟨fun h => ⟨h .row, h .col⟩, fun h => fun | .row => h.1 | .col => h.2⟩
    rw [h]
    fin_cases f <;> fin_cases g
    · refine iff_of_false (fun h => ?_) (by decide)
      have h₁ := h.1 1 (by decide)
      simp only [fitness, Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val_one] at h₁
      linarith
    · refine iff_of_true ⟨fun a ha => ?_, fun a ha => ?_⟩ (by decide)
      · obtain rfl : a = 1 := Fin.eq_one_of_ne_zero a ha
        simp only [fitness, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one]
        linarith
      · obtain rfl : a = 0 := (Fin.eq_zero_or_eq_succ a).resolve_right fun ⟨j, hj⟩ => ha <| by
          rw [hj, Subsingleton.elim j 0]
          rfl
        simp only [fitness, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one]
        linarith
    · refine iff_of_true ⟨fun a ha => ?_, fun a ha => ?_⟩ (by decide)
      · obtain rfl : a = 0 := (Fin.eq_zero_or_eq_succ a).resolve_right fun ⟨j, hj⟩ => ha <| by
          rw [hj, Subsingleton.elim j 0]
          rfl
        simp only [fitness, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one]
        linarith
      · obtain rfl : a = 1 := Fin.eq_one_of_ne_zero a ha
        simp only [fitness, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one]
        linarith
    · refine iff_of_false (fun h => ?_) (by decide)
      have h₁ := h.1 0 (by decide)
      simp only [fitness, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one] at h₁
      linarith
  refine (isEvolutionarilyStable_ofGames_iff (fun _ => one_pos) _).trans ⟨?_, ?_⟩
  · rintro ⟨f, g, rfl, h⟩
    have hne := (hstrict (f ()) (g ())).1 (h ())
    have hf : f = fun _ => f () := rfl
    have hg : g = fun _ => g () := rfl
    rw [hf, hg]
    revert hne
    generalize f () = a, g () = d
    intro hne
    fin_cases a <;> fin_cases d
    · exact absurd rfl hne
    · exact .inr (funext fun r => by cases r <;> rfl)
    · exact .inl (funext fun r => by cases r <;> rfl)
    · exact absurd rfl hne
  · rintro (rfl | rfl)
    · exact ⟨fun _ => 1, fun _ => 0, funext fun r => by cases r <;> rfl,
        fun _ => (hstrict 1 0).2 (by decide)⟩
    · exact ⟨fun _ => 0, fun _ => 1, funext fun r => by cases r <;> rfl,
        fun _ => (hstrict 0 1).2 (by decide)⟩

/-! ## Rain and sunshine -/

/-- The share of hawks is `v / c`. -/
@[expose] noncomputable def balance (v c : ℝ) (hv : 0 < v) (hvc : v < c) : StdSimplex ℝ (Fin 2) :=
  .duple 0 1 (s := 1 - v / c) (t := v / c)
    (sub_nonneg.2 ((div_le_one (hv.trans hvc)).2 hvc.le)) (div_nonneg hv.le (hv.trans hvc).le)
    (sub_add_cancel _ _)

/-- Without roles, a state resists all mutants if and only if the share of hawks is `v / c`. -/
theorem resistsMutants_iff {v c : ℝ} (hv : 0 < v) (hvc : v < c) {x : StdSimplex ℝ (Fin 2)} :
    (matching (fitness v c)).ResistsMutants x ↔ x = balance v c hv hvc := by
  have hc : 0 < c := hv.trans hvc
  have hglobal : (matching (fitness v c)).IsGloballyEvolutionarilyStable (balance v c hv hvc) := by
    intro y hy
    have h₀ : (balance v c hv hvc).weights 0 = 1 - v / c := by simp [balance, StdSimplex.duple]
    have h₁ : (balance v c hv hvc).weights 1 = v / c := by simp [balance, StdSimplex.duple]
    have hy₀ : y.weights 0 = 1 - y.weights 1 := by linarith [y.total_fin_two]
    have hne : y.weights 1 - v / c ≠ 0 := fun h => hy <| by
      refine StdSimplex.weights_inj.1 (Finsupp.ext fun a => ?_)
      fin_cases a
      · change y.weights 0 = (balance v c hv hvc).weights 0
        rw [h₀, hy₀]
        linarith
      · change y.weights 1 = (balance v c hv hvc).weights 1
        rw [h₁]
        linarith
    simp only [groupPayoff, matching, iConvexComb_eq_univ_sum, Fin.sum_univ_two, h₀, h₁, hy₀]
    simp only [fitness, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hpos : 0 < c / 2 * (y.weights 1 - v / c) ^ 2 :=
      mul_pos (half_pos hc) (sq_pos_of_ne_zero hne)
    have hid : c * (v / c) = v := mul_div_cancel₀ v hc.ne'
    generalize y.weights 1 = p at hpos
    generalize v / c = q at hid hpos
    subst hid
    linarith
  constructor
  · intro h
    exact hglobal.eq_of_isNashEquilibrium (resistsMutants_matching_iff.1 h).1
  · rintro rfl
    exact isEvolutionarilyStable_matching_iff.1 hglobal.isEvolutionarilyStable

/-- Two animals meet, and both see the weather. It rains with probability one half. The value of
the object is `v true` if it rains, and `v false` if the sun shines. -/
@[expose] noncomputable def weather (v : Bool → ℝ) (c : ℝ) :
    AsymmetricConflict Bool fun _ => Fin 2 where
  weight r s := if r = s then 1 / 2 else 0
  weight_nonneg r s := by split_ifs <;> norm_num
  weight_comm r s := by simp only [eq_comm]
  sum_weight := by norm_num [Fintype.sum_bool]
  payoff r _ := fitness (v r) c

variable {v : Bool → ℝ} {c : ℝ}

/-- There is exactly one evolutionarily stable behavior. In each weather `r`, the share of hawks is
`v r / c`. -/
theorem isEvolutionarilyStable_weather_iff (hv : ∀ r, 0 < v r) (hvc : ∀ r, v r < c)
    {b : Bool → StdSimplex ℝ (Fin 2)} : (weather v c).IsEvolutionarilyStable b ↔
      b = fun r => balance (v r) c (hv r) (hvc r) := by
  rw [isEvolutionarilyStable_iff_forall_resistsMutants
    (fun r s h => by simp only [weather, h, ite_false]) (fun r => by simp [weather]), funext_iff]
  exact forall_congr' fun r => resistsMutants_iff (hv r) (hvc r)

/-- No mixture of complete plans resists all mutants. A plan says what to do in each weather. -/
theorem not_resistsMutants_plans (hv : ∀ r, 0 < v r) (hvc : ∀ r, v r < c)
    (p : StdSimplex ℝ (Bool → Fin 2)) :
    ¬ (matching (weather v c).planPayoff).ResistsMutants p := by
  intro h
  have hb := (isEvolutionarilyStable_weather_iff hv hvc).1 (isEvolutionarilyStable_behavior h)
  have hmix (r : Bool) (a : Fin 2) : balance (v r) c (hv r) (hvc r) ≠ .single a := by
    intro heq
    have hc : 0 < c := (hv r).trans (hvc r)
    have h₁ : v r / c = (StdSimplex.single a : StdSimplex ℝ (Fin 2)).weights 1 := by
      rw [← heq]
      simp [balance, StdSimplex.duple]
    have h₂ : 0 < v r / c := div_pos (hv r) hc
    have h₃ : v r / c < 1 := (div_lt_one hc).2 (hvc r)
    rw [StdSimplex.weights_single, Finsupp.single_apply] at h₁
    split_ifs at h₁ <;> linarith
  rcases behavior_eq_single_or h Bool.false_ne_true with ⟨a, ha⟩ | ⟨a, ha⟩
  · exact hmix false a ((congrFun hb false).symm.trans ha)
  · exact hmix true a ((congrFun hb true).symm.trans ha)

end

end GameTheoryLib.Examples.HawksWithRoles
