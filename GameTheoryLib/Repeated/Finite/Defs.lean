module

public import GameTheoryLib.Repeated.Discounted.PureMinmax
public import Mathlib.Data.ENat.Basic

import GameTheoryLib.Repeated.Discounted.OneShot
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Games that are repeated a fixed number of times

The same game is played `T` times, and all players see the actions of the earlier rounds. The payoff
is the average over the rounds. The strategies are those of the infinitely repeated game. What they
prescribe after the last round does not matter.

A plan of play is an equilibrium if it ends with equilibria of the stage game, and if these last
rounds make it costly to be punished. In every equilibrium, all players get at least their minmax
value. If the stage game has no equilibrium that is better for somebody, then nothing can be used
as a punishment, and an equilibrium of the stage game is played in every round.

The actions here are pure. For mixed actions that all players can observe, take the mixed extension
as the stage game.
-/

namespace GameTheoryLib

public section

open StrategicGame

variable {N : Type*}

namespace StrategicGame

variable (S : StrategicGame N ℝ)

/-- The game `S` is played `T` times, and the payoff is the average. The strategies are those of the
infinitely repeated game, whose discount factor plays no role here.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Definition 13.5, for pure actions. -/
@[expose]
noncomputable def finitelyRepeated (T : ℕ) : StrategicGame N ℝ where
  strategy := (S.repeated 0 le_rfl zero_lt_one).Strategy
  payoff σ i := (∑ t ∈ Finset.range T,
    S.payoff ((S.repeated 0 le_rfl zero_lt_one).outcome σ t) i) / T

/-- The actions in round `t` if the players follow `σ`. -/
@[expose]
def play {T : ℕ} (σ : (S.finitelyRepeated T).Profile) (t : ℕ) : S.Profile :=
  (S.repeated 0 le_rfl zero_lt_one).outcome σ t

end StrategicGame

namespace FinitelyRepeated

variable {S : StrategicGame N ℝ} {T : ℕ}

theorem payoff_eq (σ : (S.finitelyRepeated T).Profile) (i : N) :
    (S.finitelyRepeated T).payoff σ i = (∑ t ∈ Finset.range T, S.payoff (S.play σ t) i) / T := rfl

/-- The history before round `t` consists of the earlier actions. -/
private theorem playHistory_eq (G : RepeatedGame N) (σ : G.Profile) (t : ℕ) :
    G.playHistory σ t = fun k : Fin t => G.outcome σ k := by
  induction t with
  | zero => exact funext fun k => k.elim0
  | succ t ih =>
    funext k
    cases k using Fin.lastCases with
    | last => simp [RepeatedGame.playHistory, RepeatedGame.outcome]
    | cast j => simp [RepeatedGame.playHistory, ih]

/-- Every round is played as prescribed after the earlier rounds. -/
theorem play_eq (σ : (S.finitelyRepeated T).Profile) (t : ℕ) :
    S.play σ t = fun i => σ i t fun k : Fin t => S.play σ k := by
  exact congrArg (RepeatedGame.action (S.repeated 0 le_rfl zero_lt_one) σ)
    (playHistory_eq (S.repeated 0 le_rfl zero_lt_one) σ t)

variable [DecidableEq N]

/-- If only player `i` changes the strategy, then only player `i` acts differently from what is
prescribed. -/
theorem play_deviate (σ : (S.finitelyRepeated T).Profile) (i : N)
    (τ : (S.finitelyRepeated T).strategy i) (t : ℕ) :
    S.play (deviate σ i τ) t =
      deviate (fun j => σ j t fun k : Fin t => S.play (deviate σ i τ) k) i
        (τ t fun k : Fin t => S.play (deviate σ i τ) k) := by
  conv_lhs => rw [play_eq]
  exact RepeatedGame.action_update (S.repeated 0 le_rfl zero_lt_one) σ i τ _

/-! ### Plans with punishments -/

section Plan

open Classical in
/-- The plan is `x`. If player `j` alone deviates before round `C`, then the profiles `p j` are
played in all later rounds. Other deviations have no consequences. For `C = ⊤` the plan never ends.
-/
@[expose]
noncomputable def plan (x : ℕ → S.Profile) (C : ℕ∞) (p : N → ℕ → S.Profile) (T : ℕ) :
    (S.finitelyRepeated T).Profile := fun i t h =>
  if H : ∃ (j : N) (k : Fin t), ((k : ℕ) : ℕ∞) < C ∧ (∀ l < k, h l = x l) ∧ h k ≠ x k ∧
    ∃ b, h k = deviate (x k) j b then p H.choose t i else x t i

variable {x : ℕ → S.Profile} {C : ℕ∞} {p : N → ℕ → S.Profile}

private theorem plan_of_eq {t : ℕ} {h : Fin t → S.Profile}
    (hh : ∀ k : Fin t, ((k : ℕ) : ℕ∞) < C → h k = x k) : (fun i => plan x C p T i t h) = x t := by
  funext i
  refine dite_eq_right ?_
  rintro ⟨j, k, hk, -, hne, -⟩
  exact hne (hh k hk)

private theorem plan_of_deviation {t : ℕ} {h : Fin t → S.Profile} {i : N} {k : Fin t}
    (hk : ((k : ℕ) : ℕ∞) < C) (hl : ∀ l < k, h l = x l) (hne : h k ≠ x k) {b : S.strategy i}
    (hb : h k = deviate (x k) i b) : (fun j => plan x C p T j t h) = p i t := by
  have H : ∃ (j : N) (k : Fin t), ((k : ℕ) : ℕ∞) < C ∧ (∀ l < k, h l = x l) ∧ h k ≠ x k ∧
      ∃ b, h k = deviate (x k) j b := ⟨i, k, hk, hl, hne, b, hb⟩
  have hi : H.choose = i := by
    obtain ⟨k', hk', hl', hne', b', hb'⟩ := H.choose_spec
    have hkk : k' = k := by
      rcases lt_trichotomy k' k with h' | h' | h'
      exacts [absurd (hl k' h') hne', h', absurd (hl' k h') hne]
    subst hkk
    by_contra hij
    apply hne
    rw [hb]
    funext j
    by_cases hj : j = i
    · subst hj
      have := congrFun hb' j
      rw [hb] at this
      exact this.trans (deviate_of_ne _ _ (Ne.symm hij))
    · exact deviate_of_ne _ _ hj
  funext j
  simp only [plan, H, ↓reduceDIte]
  rw [hi]

/-- If nobody deviates, then the plan is played. -/
theorem play_plan (t : ℕ) : S.play (plan x C p T) t = x t := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    rw [play_eq]
    exact plan_of_eq fun k _ => ih k k.2

/-- If player `i` leaves the plan, then either nothing happens before round `C`, or there is a first
round `k` in which the player deviates, and the others punish from then on. -/
theorem play_deviate_plan (i : N) (τ : (S.finitelyRepeated T).strategy i) :
    (∀ t : ℕ, (t : ℕ∞) < C → S.play (deviate (plan x C p T) i τ) t = x t) ∨
      ∃ k : ℕ, (k : ℕ∞) < C ∧ (∀ t < k, S.play (deviate (plan x C p T) i τ) t = x t) ∧
        (∃ b, S.play (deviate (plan x C p T) i τ) k = deviate (x k) i b) ∧
        ∀ t > k, ∃ b, S.play (deviate (plan x C p T) i τ) t = deviate (p i t) i b := by
  set y := S.play (deviate (plan x C p T) i τ) with hy
  have hdev := play_deviate (plan x C p T) i τ
  by_cases hall : ∀ t : ℕ, (t : ℕ∞) < C → y t = x t
  · exact .inl hall
  · push Not at hall
    classical
    let k := Nat.find hall
    obtain ⟨hkC, hk⟩ : (k : ℕ∞) < C ∧ y k ≠ x k := Nat.find_spec hall
    have hbefore (l : ℕ) (hl : l < k) : y l = x l := by
      by_contra h
      exact Nat.find_min hall hl ⟨(Nat.cast_lt.2 hl).trans hkC, h⟩
    obtain ⟨b, hb⟩ : ∃ b, y k = deviate (x k) i b :=
      ⟨_, by rw [hy, hdev k, plan_of_eq fun l _ => hbefore l l.2]⟩
    refine .inr ⟨k, hkC, hbefore, ⟨b, hb⟩, fun t ht =>
      ⟨τ t fun l : Fin t => S.play (deviate (plan x C p T) i τ) l, ?_⟩⟩
    rw [hy, hdev t, plan_of_deviation (k := ⟨k, ht⟩) hkC (fun l hl => hbefore l hl) hk hb]

/-- **A plan with punishments is an equilibrium** under two conditions. From round `C` on, an
equilibrium of the stage game is played in every round. Before round `C`, nobody gains by one
deviation if the punishment gives at most `w i` in each later round.

The proof of the folk theorem in Maschler, Solan & Zamir, *Game Theory* (2nd ed.), §13.4.2, uses
such a plan. For `C = 0` this is Theorem 13.6. -/
theorem isNashEquilibrium_plan {C : ℕ} (hC : C ≤ T) {w : N → ℝ}
    (hlate : ∀ t, C ≤ t → t < T → S.IsNashEquilibrium (x t))
    (hp : ∀ i t b, S.payoff (deviate (p i t) i b) i ≤ w i)
    (hearly : ∀ i, ∀ t < C, ∀ b, S.payoff (deviate (x t) i b) i + ((T : ℝ) - t - 1) * w i ≤
      ∑ s ∈ Finset.Ico t T, S.payoff (x s) i) :
    (S.finitelyRepeated T).IsNashEquilibrium (plan x C p T) := by
  intro i τ
  rw [payoff_eq, payoff_eq]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg T)
  simp only [play_plan]
  rcases play_deviate_plan (x := x) (C := C) (p := p) i τ with hall | ⟨k, hkC, hbefore, ⟨b, hb⟩, h⟩
  · refine Finset.sum_le_sum fun t ht => ?_
    rw [Finset.mem_range] at ht
    rcases lt_or_ge t C with h | h
    · rw [hall t (Nat.cast_lt.2 h)]
    · rw [play_deviate, plan_of_eq fun k hk => hall k hk]
      exact hlate t h ht i _
  · rw [Nat.cast_lt] at hkC
    have hafter (t : ℕ) (ht : k < t) :
        S.payoff (S.play (deviate (plan x C p T) i τ) t) i ≤ w i := by
      obtain ⟨b, hb⟩ := h t ht
      rw [hb]
      exact hp i t b
    have hkT : k < T := hkC.trans_le hC
    rw [← Finset.sum_range_add_sum_Ico _ hkT.le, ← Finset.sum_range_add_sum_Ico _ hkT.le]
    refine add_le_add (Finset.sum_le_sum fun l hl => ?_) ((le_trans ?_ (hearly i k hkC b)))
    · rw [hbefore l (Finset.mem_range.1 hl)]
    · rw [Finset.sum_eq_sum_Ico_succ_bot hkT, hb]
      refine add_le_add le_rfl ?_
      refine (Finset.sum_le_card_nsmul _ _ (w i) fun t ht => hafter t ?_).trans_eq ?_
      · exact (Finset.mem_Ico.1 ht).1
      · rw [Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hkT]
        push_cast
        ring

/-- If an equilibrium of the stage game is played in each round, whatever happened before, then this
is an equilibrium of the repeated game.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Theorem 13.6, for pure actions. -/
theorem exists_isNashEquilibrium_of_forall
    (hx : ∀ t < T, S.IsNashEquilibrium (x t)) :
    ∃ σ, (S.finitelyRepeated T).IsNashEquilibrium σ ∧ ∀ t, S.play σ t = x t := by
  classical
  let σ : (S.finitelyRepeated T).Profile := fun i t _ => x t i
  have hσ (t : ℕ) : S.play σ t = x t := play_eq σ t
  refine ⟨σ, fun i τ => ?_, hσ⟩
  rw [payoff_eq, payoff_eq]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun t ht => ?_) (Nat.cast_nonneg T)
  rw [play_deviate, hσ]
  exact hx t (Finset.mem_range.1 ht) i _

end Plan

/-! ### What each player can secure -/

section Security

/-- Up to a small error, a player always has a reply that gives the minmax value. -/
theorem exists_reply {i : N} (hb : S.BoundedPayoff i) {ε : ℝ} (hε : 0 < ε)
    (a : S.Profile) : ∃ b, S.pureMinmax i - ε ≤ S.payoff (deviate a i b) i := by
  by_contra h
  push Not at h
  have := pureMinmax_le hb a fun b => (h b).le
  linarith

/-- Against given strategies of the others, a player has a strategy that gives almost the minmax
value, whatever the number of rounds is. -/
theorem exists_strategy {i : N} (hb : S.BoundedPayoff i) {ε : ℝ} (hε : 0 < ε)
    (σ : (S.repeated 0 le_rfl zero_lt_one).Profile) :
    ∃ τ : (S.repeated 0 le_rfl zero_lt_one).Strategy i, ∀ T ≠ 0,
      S.pureMinmax i - ε ≤
        (S.finitelyRepeated T).payoff (deviate (G := S.finitelyRepeated T) σ i τ) i := by
  choose r hr using exists_reply (S := S) hb hε
  have key {T : ℕ} (hT : T ≠ 0) (σ : (S.finitelyRepeated T).Profile) :
      S.pureMinmax i - ε ≤ (S.finitelyRepeated T).payoff
        (deviate σ i fun t h => r fun j => σ j t h) i := by
    let τ : (S.finitelyRepeated T).strategy i := fun t h => r fun j => σ j t h
    change _ ≤ (S.finitelyRepeated T).payoff (deviate σ i τ) i
    rw [payoff_eq, le_div_iff₀ (by positivity), mul_comm]
    have := Finset.card_nsmul_le_sum (Finset.range T)
      (fun t => S.payoff (S.play (deviate σ i τ) t) i) (S.pureMinmax i - ε) fun t _ => by
        rw [play_deviate]
        exact hr _
    rwa [Finset.card_range, nsmul_eq_mul] at this
  exact ⟨fun t h => r fun j => σ j t h, fun T hT => key hT σ⟩

/-- In an equilibrium, every player gets at least the minmax value.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Theorem 13.8, for pure actions. -/
theorem pureMinmax_le_payoff (hT : T ≠ 0) {i : N} (hb : S.BoundedPayoff i)
    {σ : (S.finitelyRepeated T).Profile} (hσ : (S.finitelyRepeated T).IsNashEquilibrium σ) :
    S.pureMinmax i ≤ (S.finitelyRepeated T).payoff σ i := by
  refine le_of_forall_sub_le fun ε hε => ?_
  obtain ⟨τ, hτ⟩ := exists_strategy hb hε σ
  exact (hτ T hT).trans (hσ i τ)

omit [DecidableEq N] in
/-- The average payoffs of any strategies are feasible. -/
theorem payoff_mem_feasiblePayoffs (hT : T ≠ 0) (σ : (S.finitelyRepeated T).Profile) :
    (S.finitelyRepeated T).payoff σ ∈ S.feasiblePayoffs := by
  have h : (S.finitelyRepeated T).payoff σ =
      ∑ t ∈ Finset.range T, (T : ℝ)⁻¹ • S.payoff (S.play σ t) := by
    funext i
    rw [payoff_eq, div_eq_inv_mul, Finset.mul_sum, Finset.sum_apply]
    rfl
  rw [h]
  exact (convex_convexHull ℝ _).sum_mem (fun _ _ => by positivity) (by simp [hT])
    fun t _ => subset_convexHull ℝ _ ⟨_, rfl⟩

/-- **Without a reward, there is no cooperation.** Let no equilibrium of the stage game give anybody
more than the minmax value. Then every equilibrium of the repeated game plays an equilibrium of the
stage game in every round. -/
theorem isNashEquilibrium_play (hb : ∀ i, S.BoundedPayoff i)
    (hS : ∀ a, S.IsNashEquilibrium a → ∀ i, S.payoff a i ≤ S.pureMinmax i)
    {σ : (S.finitelyRepeated T).Profile} (hσ : (S.finitelyRepeated T).IsNashEquilibrium σ) {t : ℕ}
    (ht : t < T) : S.IsNashEquilibrium (S.play σ t) := by
  -- Start with the last round.
  obtain ⟨n, hn⟩ : ∃ n, t + n + 1 = T := ⟨T - t - 1, by omega⟩
  induction n using Nat.strong_induction_on generalizing t with
  | _ n ih =>
    have hlater (s : ℕ) (hs : t < s) (hsT : s < T) : S.IsNashEquilibrium (S.play σ s) :=
      ih (T - s - 1) (by omega) hsT (by omega)
    intro i b
    by_contra hgain
    push Not at hgain
    -- Deviate in round `t`, and secure the minmax value later.
    set g := S.payoff (deviate (S.play σ t) i b) i - S.payoff (S.play σ t) i with hg
    have hg₀ : 0 < g := sub_pos.2 hgain
    have hT₀ : (0 : ℝ) < T := Nat.cast_pos.2 (by omega)
    choose r hr using exists_reply (S := S) (hb i) (show 0 < g / (2 * T) by positivity)
    let τ : (S.finitelyRepeated T).strategy i := fun s h =>
      if s < t then σ i s h else if s = t then
        if hst : s = t then b else σ i s h
      else r fun j => σ j s h
    have hτ := play_deviate σ i τ
    have hbefore (s : ℕ) (hs : s < t) : S.play (deviate σ i τ) s = S.play σ s := by
      induction s using Nat.strong_induction_on with
      | _ s ihs =>
        have hh : (fun k : Fin s => S.play (deviate σ i τ) k) = fun k : Fin s => S.play σ k :=
          funext fun k => ihs k k.2 (k.2.trans hs)
        rw [hτ, hh, play_eq σ s]
        simp only [τ, hs, ↓reduceIte]
        exact deviate_eq_self (fun j => σ j s fun k : Fin s => S.play σ k) i
    have hat : S.play (deviate σ i τ) t = deviate (S.play σ t) i b := by
      have hh : (fun k : Fin t => S.play (deviate σ i τ) k) = fun k : Fin t => S.play σ k :=
        funext fun k => hbefore k k.2
      rw [hτ, hh, play_eq σ t]
      simp only [τ, lt_irrefl, ↓reduceIte, ↓reduceDIte]
    have hafter (s : ℕ) (hs : t < s) (hsT : s < T) :
        S.payoff (S.play σ s) i - g / (2 * T) ≤ S.payoff (S.play (deviate σ i τ) s) i := by
      refine (sub_le_sub_right (hS _ (hlater s hs hsT) i) _).trans ?_
      rw [hτ]
      simp only [τ, not_lt.2 hs.le, hs.ne', ↓reduceIte]
      exact hr _
    have hle := hσ i τ
    rw [payoff_eq, payoff_eq, div_le_div_iff_of_pos_right hT₀,
      ← Finset.sum_range_add_sum_Ico _ ht.le, ← Finset.sum_range_add_sum_Ico _ ht.le,
      Finset.sum_congr rfl fun s hs => by rw [hbefore s (Finset.mem_range.1 hs)],
      add_le_add_iff_left, Finset.sum_eq_sum_Ico_succ_bot ht, Finset.sum_eq_sum_Ico_succ_bot ht,
      hat] at hle
    have hsum := Finset.sum_le_sum fun s (hs : s ∈ Finset.Ico (t + 1) T) =>
      hafter s (Finset.mem_Ico.1 hs).1 (Finset.mem_Ico.1 hs).2
    rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at hsum
    have hcard : ((T - (t + 1) : ℕ) : ℝ) * (g / (2 * T)) ≤ g / 2 := by
      have : ((T - (t + 1) : ℕ) : ℝ) ≤ T := Nat.cast_le.2 (Nat.sub_le _ _)
      calc ((T - (t + 1) : ℕ) : ℝ) * (g / (2 * T)) ≤ T * (g / (2 * T)) := by gcongr
        _ = g / 2 := by field_simp
    linarith

end Security

end FinitelyRepeated

end

end GameTheoryLib
