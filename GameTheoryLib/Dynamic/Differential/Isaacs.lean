module

public import GameTheoryLib.Dynamic.Differential.Basic
public import GameTheoryLib.NormalForm.TwoPlayer

/-!
# The Hamilton–Jacobi–Isaacs equation

A controller minimizes the cost of a differential game and a disturbance maximizes it. A function
`V` of time and state solves the equation of Isaacs if, at each time and state, the static game with
the cost rate of `V` has a saddle point of value zero. Then the saddle actions, used as feedback,
are optimal for both players, and `V` is the value of the game.

A deviating player may use any actions, as long as there is a play. A feedback saddle must have a
play from each time and state. For given feedback rules, this is a question about a differential
equation, and `exists_isPlay` in `Trajectory` gives conditions.
-/

namespace GameTheoryLib.DifferentialGame

@[expose] public section

open Set

variable {X U W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  (G : DifferentialGame X (U × W) ℝ)

/-- The static game at time `t` and state `x`, with the cost rate of `V`.

Reference: Başar & Olsder, *Dynamic Noncooperative Game Theory* (2nd ed.), §6.5.2,
Corollary 6.6 and Remark 6.19. -/
noncomputable def isaacsGame (V : ℝ × X → ℝ) (t : ℝ) (x : X) : ZeroSumGame U W ℝ where
  cost u w := G.costRate V t x (u, w)

/-- A pair of feedback rules is a feedback saddle if, from each time and state, no actions of the
disturbance against `p` give a higher cost than any actions of the controller against `q`.

The rules must have a play from each time and state. Otherwise, rules without any play would be a
saddle. A deviation counts only if it has a play.

Reference: Başar & Olsder, *Dynamic Noncooperative Game Theory* (2nd ed.), §6.5.2,
Corollary 6.6 and Remark 6.19. -/
structure IsFeedbackSaddle (p : ℝ → X → U) (q : ℝ → X → W) : Prop where
  /-- The rules have a play from each time and state. -/
  exists_isPlay : ∀ s ∈ Icc 0 G.horizon, ∀ x₀, ∃ x : ℝ → X, x s = x₀ ∧
    G.IsPlay s x fun t => (p t (x t), q t (x t))
  /-- No actions against `p` give a higher cost than any actions against `q`. -/
  cost_le : ∀ s ∈ Icc 0 G.horizon, ∀ (x y : ℝ → X) (u : ℝ → U) (w : ℝ → W), x s = y s →
    G.IsPlay s x (fun t => (p t (x t), w t)) → G.IsPlay s y (fun t => (u t, q t (y t))) →
      G.cost s x (fun t => (p t (x t), w t)) ≤ G.cost s y fun t => (u t, q t (y t))

variable {G} {V : ℝ × X → ℝ} {s : ℝ} {x : ℝ → X}

/-- If a feedback rule keeps the cost rate of `V` at or below zero against every disturbance, then
it secures the cost `V`. -/
theorem IsPlay.cost_le_of_control {p : ℝ → X → U} {w : ℝ → W}
    (h : G.IsPlay s x fun t => (p t (x t), w t)) (hV : G.IsRegular V) (hs : s ∈ Icc 0 G.horizon)
    (hT : ∀ y, G.terminalCost y ≤ V (G.horizon, y))
    (hp : ∀ t ∈ Ioo 0 G.horizon, ∀ y w, (G.isaacsGame V t y).cost (p t y) w ≤ 0) :
    G.cost s x (fun t => (p t (x t), w t)) ≤ V (s, x s) :=
  h.cost_le hV hs hT fun t ht => hp t ⟨hs.1.trans_lt ht.1, ht.2⟩ _ _

/-- If the disturbance has an answer to every action of the controller that keeps the cost rate of
`V` at or above zero, then no controller can push the cost below `V`. The answer may depend on the
current action. -/
theorem IsPlay.le_cost_of_response {q : ℝ → X → U → W} {u : ℝ → U}
    (h : G.IsPlay s x fun t => (u t, q t (x t) (u t))) (hV : G.IsRegular V)
    (hs : s ∈ Icc 0 G.horizon) (hT : ∀ y, V (G.horizon, y) ≤ G.terminalCost y)
    (hq : ∀ t ∈ Ioo 0 G.horizon, ∀ y u, 0 ≤ (G.isaacsGame V t y).cost u (q t y u)) :
    V (s, x s) ≤ G.cost s x fun t => (u t, q t (x t) (u t)) :=
  h.le_cost hV hs hT fun t ht => hq t ⟨hs.1.trans_lt ht.1, ht.2⟩ _ _

variable (G V) in
/-- The Hamilton–Jacobi–Isaacs equation with feedback rules `p` and `q`: at each interior time and
each state, they are a saddle point of the static game, its value is zero, and `V` agrees with the
terminal cost at the end.

Reference: Başar & Olsder, *Dynamic Noncooperative Game Theory* (2nd ed.), §6.5.2,
Corollary 6.6 and Remark 6.19. -/
structure SolvesIsaacs (p : ℝ → X → U) (q : ℝ → X → W) : Prop extends G.IsRegular V where
  /-- The value at the end is the terminal cost. -/
  terminal : ∀ y, V (G.horizon, y) = G.terminalCost y
  /-- The feedback actions are a saddle point. -/
  isSaddlePoint : ∀ t ∈ Ioo 0 G.horizon, ∀ y, (G.isaacsGame V t y).IsSaddlePoint (p t y) (q t y)
  /-- The value of the static game is zero. -/
  cost_eq_zero : ∀ t ∈ Ioo 0 G.horizon, ∀ y, (G.isaacsGame V t y).cost (p t y) (q t y) = 0

namespace SolvesIsaacs

variable {p : ℝ → X → U} {q : ℝ → X → W}

/-- The rule `p` secures the cost `V` against every disturbance. -/
theorem cost_le (h : G.SolvesIsaacs V p q) (hs : s ∈ Icc 0 G.horizon) {w : ℝ → W}
    (hx : G.IsPlay s x fun t => (p t (x t), w t)) :
    G.cost s x (fun t => (p t (x t), w t)) ≤ V (s, x s) :=
  hx.cost_le_of_control h.toIsRegular hs (fun y => (h.terminal y).ge) fun t ht y w =>
    (h.isSaddlePoint t ht y (p t y) w).trans_eq (h.cost_eq_zero t ht y)

/-- The rule `q` secures the cost `V` against every controller. -/
theorem le_cost (h : G.SolvesIsaacs V p q) (hs : s ∈ Icc 0 G.horizon) {u : ℝ → U}
    (hx : G.IsPlay s x fun t => (u t, q t (x t))) :
    V (s, x s) ≤ G.cost s x fun t => (u t, q t (x t)) :=
  hx.le_cost_of_response (q := fun t y _ => q t y) h.toIsRegular hs (fun y => (h.terminal y).le)
    fun t ht y u => (h.cost_eq_zero t ht y).symm.trans_le (h.isSaddlePoint t ht y u (q t y))

/-- If both players use their rules, then the cost is `V`. -/
theorem cost_eq (h : G.SolvesIsaacs V p q) (hs : s ∈ Icc 0 G.horizon)
    (hx : G.IsPlay s x fun t => (p t (x t), q t (x t))) :
    G.cost s x (fun t => (p t (x t), q t (x t))) = V (s, x s) :=
  le_antisymm (h.cost_le hs hx) (h.le_cost hs hx)

/-- **Verification theorem of Isaacs.** Feedback rules that solve the Hamilton–Jacobi–Isaacs
equation and have plays are a feedback saddle of the differential game.

Reference: Başar & Olsder, *Dynamic Noncooperative Game Theory* (2nd ed.), §6.5.2,
Corollary 6.6 and Remark 6.19. -/
theorem isFeedbackSaddle (h : G.SolvesIsaacs V p q)
    (hplay : ∀ s ∈ Icc 0 G.horizon, ∀ x₀, ∃ x : ℝ → X, x s = x₀ ∧
      G.IsPlay s x fun t => (p t (x t), q t (x t))) :
    G.IsFeedbackSaddle p q :=
  ⟨hplay, fun _ hs _ _ _ _ hxy hx hy => (h.cost_le hs hx).trans (hxy ▸ h.le_cost hs hy)⟩

end SolvesIsaacs

end

end GameTheoryLib.DifferentialGame
