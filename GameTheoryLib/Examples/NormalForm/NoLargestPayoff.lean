module

public import GameTheoryLib.NormalForm.BetterReplySecure
public import Mathlib.Analysis.Convex.Quasiconvex

import Mathlib.Tactic.Linarith

/-!
# Reny's theorem needs bounded payoffs

One player chooses a number `x` from `0` to `1`, and gets `1 / (1 - x)` for `x < 1`, but nothing for
`x = 1`. There is no best choice. But all other conditions of Reny's theorem hold: the choices are a
compact interval, the payoff is quasi-concave, and the game is better-reply secure. The reason is
that the payoffs near `x = 1` have no finite limit except zero.
-/

namespace GameTheoryLib.Examples.NoLargestPayoff

@[expose] public section

open Filter Function Set Topology

/-- One player chooses `x` from `0` to `1` and gets `1 / (1 - x)`. For `x = 1`, this is zero in
Lean. -/
noncomputable def game : ConstrainedGame Unit (fun _ => ℝ) ℝ where
  actions _ := Icc 0 1
  payoff x _ := (1 - x ())⁻¹

private theorem ownPayoff_eq (x : Unit → ℝ) (i : Unit) (a : ℝ) :
    game.ownPayoff x i a = (1 - a)⁻¹ := by
  simp [ConstrainedGame.ownPayoff, game]

/-- Every choice can be improved. -/
theorem exists_better {b : ℝ} (hb : b ∈ Icc (0 : ℝ) 1) :
    ∃ a ∈ Icc (0 : ℝ) 1, (1 - b)⁻¹ < (1 - a)⁻¹ := by
  rcases hb.2.eq_or_lt with rfl | h
  · exact ⟨0, by simp, by simp⟩
  · refine ⟨(b + 1) / 2, ⟨by linarith [hb.1], by linarith⟩, ?_⟩
    exact inv_strictAnti₀ (by linarith) (by linarith)

/-- The game has no equilibrium. -/
theorem not_isNashEquilibrium (σ : game.toStrategicGame.Profile) :
    ¬ game.toStrategicGame.IsNashEquilibrium σ := by
  intro h
  obtain ⟨a, ha, hlt⟩ := exists_better (σ ()).2
  have := h () ⟨a, ha⟩
  have hdev := congrArg (fun b : game.actions () => (1 - b.1)⁻¹)
    (StrategicGame.deviate_self (G := game.toStrategicGame) σ () ⟨a, ha⟩)
  exact absurd hlt (not_lt.2 (hdev.symm.trans_le this))

/-- The payoff is quasi-concave. -/
theorem quasiconcaveOn (x : Unit → ℝ) (i : Unit) :
    QuasiconcaveOn ℝ (game.actions i) (game.ownPayoff x i) := by
  refine fun r => OrdConnected.convex ⟨fun p hp q hq b hb =>
    ⟨⟨hp.1.1.trans hb.1, hb.2.trans hq.1.2⟩, ?_⟩⟩
  have hp₂ := hp.2
  have hq₂ := hq.2
  rw [ownPayoff_eq] at hp₂ hq₂ ⊢
  rcases (hb.2.trans hq.1.2).eq_or_lt with h | h
  · have : q = 1 := le_antisymm hq.1.2 (h ▸ hb.2)
    rw [this] at hq₂
    rwa [h]
  · exact hp₂.trans (inv_anti₀ (by linarith) (by linarith [hb.1]))

/-- The game is better-reply secure. -/
theorem isBetterReplySecure : game.IsBetterReplySecure := by
  rintro x hx - v hv
  have hx' : x () ∈ Icc (0 : ℝ) 1 := hx () (mem_univ _)
  -- The payoffs have no finite limit except the payoff at `x`.
  have hvx : v () = (1 - x ())⁻¹ := by
    obtain ⟨l, _, h₁, h₂⟩ := ConstrainedGame.exists_filter_of_mem_closure hv
    have h₃ : Tendsto (fun y : Unit → ℝ => 1 - y ()) l (𝓝 (1 - x ())) :=
      ((continuous_const.sub (continuous_apply ())).tendsto x).mono_left
        (h₁.trans nhdsWithin_le_nhds)
    have h₄ : Tendsto (fun y : Unit → ℝ => (1 - y ())⁻¹) l (𝓝 (v ())) :=
      ((continuous_apply ()).tendsto v).comp h₂
    rcases hx'.2.eq_or_lt with h | h
    · -- The product of `1 - y` and its inverse is zero or one.
      have h₅ := (h₄.mul h₄).mul h₃
      rw [h, sub_self, mul_zero] at h₅
      have h₆ : (fun y : Unit → ℝ => (1 - y ())⁻¹ * (1 - y ())⁻¹ * (1 - y ())) =
          fun y => (1 - y ())⁻¹ := by
        funext y
        rcases eq_or_ne (1 - y ()) 0 with h | h
        · simp [h]
        · rw [mul_assoc, inv_mul_cancel₀ h, mul_one]
      rw [h₆] at h₅
      rw [h, sub_self, inv_zero]
      exact tendsto_nhds_unique h₄ h₅
    · exact tendsto_nhds_unique h₄ (h₃.inv₀ (by linarith))
  obtain ⟨a, ha, hlt⟩ := exists_better hx'
  exact ⟨(), a, ha, _, hvx.trans_lt hlt, Eventually.of_forall fun y => (ownPayoff_eq y () a).ge⟩

end

end GameTheoryLib.Examples.NoLargestPayoff
