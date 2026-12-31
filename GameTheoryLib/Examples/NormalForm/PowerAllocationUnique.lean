module

public import GameTheoryLib.Examples.NormalForm.PowerAllocationPlay
public import GameTheoryLib.MathlibExtras.GenericProducts

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Power allocation with one equilibrium

All users send to the same receiver and split their power budgets over the channels. In general,
there can be several equilibria, for example if all gains are equal. But for almost all gains there
is only one equilibrium, for all noise levels and all positive budgets. Then repeated water-filling
converges to it from every start.

All equilibria have the same received power on each channel. So the levels of the users are also the
same. A user only sends on channels where the gain is the total power on the channel divided by the
level. So the gains agree with a product on all channels where two equilibria differ. For almost all
gains, this is not possible.
-/

namespace GameTheoryLib.Examples.PowerAllocation

@[expose] public section

open Filter Function MathlibExtras MeasureTheory Topology

variable {N Q : Type*} [Fintype N] [DecidableEq N] [Fintype Q] [Nonempty Q] {h : N → Q → ℝ}
  {s : Q → ℝ} {P : N → ℝ}

/-- At an equilibrium, each user has a level. It is at most the total power on each channel divided
by the gain, with equality on the channels that the user uses. -/
private theorem exists_level (hh : ∀ i q, 0 < h i q) (hs : ∀ q, 0 < s q) (hP : ∀ i, 0 < P i)
    {σ : (game h s P).toStrategicGame.Profile}
    (hσ : (game h s P).toStrategicGame.IsNashEquilibrium σ) (i : N) :
    ∃ ν, (∀ q, ν ≤ (s q + received h (fun j => (σ j).val) q) / h i q) ∧
      (∀ q, (σ i).val q ≠ 0 → ν = (s q + received h (fun j => (σ j).val) q) / h i q) ∧
      ∑ q, (σ i).val q = P i := by
  obtain ⟨ν, hν, hsum⟩ := (isNashEquilibrium_iff_waterFill hh hs hP σ).1 hσ i
  have htot (q : Q) : (s q + received h (fun j => (σ j).val) q) / h i q =
      interference h s (fun j => (σ j).val) i q / h i q + (σ i).val q := by
    have := (hh i q).ne'
    rw [received, interference, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    field_simp
    ring
  refine ⟨ν, fun q => ?_, fun q hq => ?_, hsum⟩
  · rw [htot, congrFun hν q, waterFill]
    linarith [le_max_left (ν - interference h s (fun j => (σ j).val) i q / h i q) 0]
  · rw [htot, congrFun hν q]
    rw [congrFun hν q] at hq
    rcases max_choice (ν - interference h s (fun j => (σ j).val) i q / h i q) 0 with h₁ | h₁
    · rw [waterFill, h₁]
      ring
    · exact absurd h₁ hq

/-- If the gains agree with products only on few places, then there is only one equilibrium. -/
theorem isNashEquilibrium_unique (hh : ∀ i q, 0 < h i q) (hs : ∀ q, 0 < s q)
    (hP : ∀ i, 0 < P i) (hg : HasFewProducts h) {σ τ : (game h s P).toStrategicGame.Profile}
    (hσ : (game h s P).toStrategicGame.IsNashEquilibrium σ)
    (hτ : (game h s P).toStrategicGame.IsNashEquilibrium τ) : σ = τ := by
  have hrec (q : Q) := received_eq hh hs hσ hτ q
  set T : Q → ℝ := fun q => s q + received h (fun j => (σ j).val) q with hT
  have hTpos (q : Q) : 0 < T q := add_pos_of_pos_of_nonneg (hs q)
    (Finset.sum_nonneg fun j _ => mul_nonneg (hh j q).le ((σ j).property.1 q))
  -- Both equilibria have the same levels.
  have hlevel (i : N) : ∃ ν, 0 < ν ∧ ∑ q, (σ i).val q = P i ∧ ∑ q, (τ i).val q = P i ∧
      ∀ q, (σ i).val q - (τ i).val q ≠ 0 → h i q = ν⁻¹ * T q := by
    obtain ⟨ν, h₁, h₂, h₃⟩ := exists_level hh hs hP hσ i
    obtain ⟨μ, h₄, h₅, h₆⟩ := exists_level hh hs hP hτ i
    simp only [← hrec] at h₄ h₅
    have hused {x : Q → ℝ} (hx : ∑ q, x q = P i) : ∃ q, x q ≠ 0 := by
      by_contra! h₀
      simp only [h₀, Finset.sum_const_zero] at hx
      exact (hP i).ne hx
    obtain ⟨q₁, hq₁⟩ := hused h₃
    obtain ⟨q₂, hq₂⟩ := hused h₆
    have hνμ : ν = μ := le_antisymm (h₅ q₂ hq₂ ▸ h₁ q₂) (h₂ q₁ hq₁ ▸ h₄ q₁)
    have hν : 0 < ν := h₂ q₁ hq₁ ▸ div_pos (hTpos q₁) (hh i q₁)
    refine ⟨ν, hν, h₃, h₆, fun q hq => ?_⟩
    have h₇ : ν = T q / h i q := by
      by_cases h₀ : (σ i).val q = 0
      · exact hνμ.trans (h₅ q fun h₈ => hq (by rw [h₀, h₈, sub_zero]))
      · exact h₂ q h₀
    have := hh i q
    have := hTpos q
    rw [h₇]
    field_simp
  choose ν hν hσP hτP hprod using hlevel
  -- The difference of the equilibria, divided by the levels, has zero sums.
  have he := hg (fun i q => (ν i)⁻¹ * ((σ i).val q - (τ i).val q)) (fun i => (ν i)⁻¹) T
    (fun i => by rw [← Finset.mul_sum, Finset.sum_sub_distrib, hσP, hτP, sub_self, mul_zero])
    (fun q => by
      have h₁ : ∑ i, h i q * ((σ i).val q - (τ i).val q) = 0 := by
        simp only [mul_sub, Finset.sum_sub_distrib]
        exact sub_eq_zero.2 (hrec q)
      refine (mul_eq_zero.1 ?_).resolve_left (hTpos q).ne'
      rw [← h₁, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h₀ : (σ i).val q - (τ i).val q = 0
      · rw [h₀, mul_zero, mul_zero, mul_zero]
      · rw [hprod i q h₀]
        ring)
    (fun i => inv_pos.2 (hν i)) hTpos fun i q h₀ => hprod i q (right_ne_zero_of_mul h₀)
  refine funext fun i => Subtype.ext (funext fun q => ?_)
  exact sub_eq_zero.1
    ((mul_eq_zero.1 (congrFun (congrFun he i) q)).resolve_left (inv_pos.2 (hν i)).ne')

/-- **For almost all gains there is exactly one equilibrium**, for all noise levels and all positive
budgets.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), §8.2.1.1,
page 214, which refers to Mertikopoulos et al. (2011) for the proof. -/
theorem ae_existsUnique_isNashEquilibrium :
    ∀ᵐ h : N → Q → ℝ, (∀ i q, 0 < h i q) → ∀ s : Q → ℝ, (∀ q, 0 < s q) →
      ∀ P : N → ℝ, (∀ i, 0 < P i) → ∃! σ, (game h s P).toStrategicGame.IsNashEquilibrium σ := by
  filter_upwards [ae_hasFewProducts] with h hg hh s hs P hP
  obtain ⟨σ, hσ⟩ := exists_isNashEquilibrium hh hs fun i => (hP i).le
  exact ⟨σ, hσ, fun τ hτ => isNashEquilibrium_unique hh hs hP (hg hh) hτ hσ⟩

/-- **Then repeated water-filling converges to the equilibrium.** The users fill water one after the
other, and nobody waits longer than `B` steps. -/
theorem tendsto_of_hasFewProducts (hh : ∀ i q, 0 < h i q) (hs : ∀ q, 0 < s q)
    (hP : ∀ i, 0 < P i) (hg : HasFewProducts h)
    {p : ℕ → (game h s P).toStrategicGame.Profile} {m : ℕ → N} {B : ℕ}
    (hp : (game h s P).toStrategicGame.IsTurnPlay p m B)
    {σ : (game h s P).toStrategicGame.Profile}
    (hσ : (game h s P).toStrategicGame.IsNashEquilibrium σ) (i : N) (q : Q) :
    Tendsto (fun t => (p t i).val q) atTop (𝓝 ((σ i).val q)) :=
  tendsto_of_forall_eq hh hs hP hp (g := fun p => p i q)
    (Continuous.continuousOn (by fun_prop))
    fun _ hτ => by rw [isNashEquilibrium_unique hh hs hP hg hτ hσ]

end

end GameTheoryLib.Examples.PowerAllocation
