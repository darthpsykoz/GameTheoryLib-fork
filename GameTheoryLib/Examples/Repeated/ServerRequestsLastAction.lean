module

public import GameTheoryLib.Examples.Repeated.ServerRequests
public import Mathlib.Order.Filter.AtTopBot.Defs

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The last action is not enough

Two users ask the same server, as in `ServerRequests`. If a plan only depends on the last action,
then the other user has a plan such that the first user loses a fixed amount in all rounds that are
long enough (`exists_gain_le_of_lastAction`).

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), Section
9.5.1. The book has the result without a proof.
-/

namespace GameTheoryLib.Examples.ServerRequests

public section

open Convexity Filter MathlibExtras
open scoped Topology

section LastAction

variable (f : Option Move → MixedStrategy Move)

/-- A plan that only depends on the last action. The value of `f` at `none` is for the first
slot. -/
@[expose]
def lastAction : Plan := fun h => f h.head?

/-- The probabilities from the view of the second user, and the phase of its plan. The numbers `a`,
`d`, `r` and `w` belong to a free server, for each last action of the first user. The number `p`
belongs to a server that waits for the second user. -/
private structure Belief where
  phase : Fin 3
  a : ℝ
  d : ℝ
  r : ℝ
  w : ℝ
  p : ℝ

/-- What the second user does. -/
private noncomputable def Belief.move (B : Belief) : Move :=
  if B.phase = 0 then .request else if B.phase = 1 ∧ 4 * B.p < B.r then .request else .packet

private noncomputable def Belief.mass (B : Belief) (m : Move) : ℝ :=
  B.a * (f none).weights m + B.d * (f (some .packet)).weights m +
    B.r * (f (some .request)).weights m + B.w * (f (some .wait)).weights m

private noncomputable def Belief.step (B : Belief) : Belief :=
  if B.move = .request then
    ⟨B.phase + 1, 0, 0, B.mass f .request, 0, B.mass f .packet + B.mass f .wait⟩
  else ⟨0, 0, B.mass f .packet, 0, B.mass f .wait, 0⟩

private noncomputable def belief (i : ℕ) : Belief := (Belief.step f)^[i] ⟨0, 1, 0, 0, 0, 0⟩

/-- The plan of the second user follows its view. It is a fixed sequence of actions. -/
private noncomputable def follow : Plan := fun k => .single (belief f k.length).move

private theorem gain_lastAction_congr (τ : Plan) (n : ℕ) (s : Server) (a : Move)
    (h k : List Move) : gain (lastAction f) τ n s (a :: h) k = gain (lastAction f) τ n s [a] k :=
  gain_congr (R := fun h h' => h.head? = h'.head?) (Q := Eq)
    (fun _ _ h => by simp only [lastAction, h]) (fun _ _ _ _ => rfl) (fun _ _ h => by rw [h])
    (fun _ _ _ h => by rw [h]) n s _ _ k k rfl rfl

/-- The expected gain from the view of the second user. -/
private noncomputable def Belief.value (B : Belief) (n : ℕ) (k : List Move) : ℝ :=
  B.a * gain (lastAction f) (follow f) n .free [] k +
    B.d * gain (lastAction f) (follow f) n .free [.packet] k +
      B.r * gain (lastAction f) (follow f) n .free [.request] k +
        B.w * gain (lastAction f) (follow f) n .free [.wait] k +
          B.p * gain (lastAction f) (follow f) n .second [] k

private theorem value_succ (n : ℕ) (k : List Move) : (belief f k.length).value f (n + 1) k =
    (if (belief f k.length).move = .request then (belief f k.length).p
      else if (belief f k.length).move = .packet then
        (belief f k.length).mass f .request *
          gain (lastAction f) (follow f) n .first [.request] (.packet :: k) - (belief f k.length).p
      else 0) +
      (belief f (k.length + 1)).value f n ((belief f k.length).move :: k) := by
  have hnext : belief f (k.length + 1) = (belief f k.length).step f :=
    Function.iterate_succ_apply' _ _ _
  have hτ (b : Move) : (follow f k).weights b = if (belief f k.length).move = b then 1 else 0 := by
    simp [follow, Finsupp.single_apply]
  have hs (a : Move) (k : List Move) : gain (lastAction f) (follow f) n .second [a] k =
      gain (lastAction f) (follow f) n .second [] k := gain_second _ _ _ _ _ _
  have hc := gain_lastAction_congr f (follow f) n
  rw [hnext]
  generalize belief f k.length = B at *
  have hmove : B.move = .request ∨ B.move = .packet := by
    rw [Belief.move]
    split_ifs <;> simp
  rcases hmove with hm | hm
  · simp only [Belief.value, gain, sum_move, hτ, hm, Belief.step, next, lastAction, hc _ _ [_],
      hs, List.head?_nil, List.head?_cons, Belief.mass]
    simp only [reduceCtorEq, ite_true, ite_false]
    ring
  · simp only [Belief.value, gain, sum_move, hτ, hm, Belief.step, next, lastAction, hc _ _ [_],
      hs, List.head?_nil, List.head?_cons, Belief.mass]
    simp only [reduceCtorEq, ite_true, ite_false]
    ring

private theorem mass_nonneg {B : Belief} (ha : 0 ≤ B.a) (hd : 0 ≤ B.d) (hr : 0 ≤ B.r)
    (hw : 0 ≤ B.w) (m : Move) : 0 ≤ B.mass f m := by
  have h (o : Option Move) := (f o).weights_nonneg m
  have h₁ := mul_nonneg ha (h none)
  have h₂ := mul_nonneg hd (h (some .packet))
  have h₃ := mul_nonneg hr (h (some .request))
  have h₄ := mul_nonneg hw (h (some .wait))
  unfold Belief.mass
  linarith

private theorem belief_nonneg (i : ℕ) : 0 ≤ (belief f i).a ∧ 0 ≤ (belief f i).d ∧
    0 ≤ (belief f i).r ∧ 0 ≤ (belief f i).w ∧ 0 ≤ (belief f i).p := by
  induction i with
  | zero => simp [belief]
  | succ i ih =>
    obtain ⟨ha, hd, hr, hw, -⟩ := ih
    have h := mass_nonneg f ha hd hr hw
    rw [belief, Function.iterate_succ_apply', ← belief, Belief.step]
    split_ifs
    · exact ⟨le_rfl, le_rfl, h _, le_rfl, add_nonneg (h _) (h _)⟩
    · exact ⟨le_rfl, h _, le_rfl, h _, le_rfl⟩

/-- If a request is followed by a packet with a probability of at least `1/2`, then the plan of the
second user gives it a positive amount. -/
private theorem value_le (hρ : 1 ≤ 2 * (f (some .request)).weights .packet) (n : ℕ) :
    ∀ k : List Move,
      ((belief f k.length).phase = 0 → (belief f k.length).r = 0 → (belief f k.length).p = 0 →
        (belief f k.length).value f n k ≤ (2 * (9 / 10) ^ n - 1 / 10) *
          ((belief f k.length).a + (belief f k.length).d + (belief f k.length).w)) ∧
      ((belief f k.length).phase = 1 → (belief f k.length).a = 0 → (belief f k.length).d = 0 →
        (belief f k.length).w = 0 → (belief f k.length).value f n k ≤
          (9 / 5 * (9 / 10) ^ n - 1 / 10) * ((belief f k.length).r + (belief f k.length).p)) ∧
      ((belief f k.length).phase = 2 → (belief f k.length).a = 0 → (belief f k.length).d = 0 →
        (belief f k.length).w = 0 → (belief f k.length).r ≤ (belief f k.length).p →
          (belief f k.length).value f n k ≤ 81 / 50 * (9 / 10) ^ n *
            ((belief f k.length).r + (belief f k.length).p) - (belief f k.length).p +
              (belief f k.length).r * ((f (some .request)).weights .request *
                (2 * (f (some .request)).weights .packet - 1))) := by
  have hT := total (f (some .request))
  have hs := (f (some .request)).weights_nonneg .request
  have hW := (f (some .request)).weights_nonneg .wait
  have hmr (B : Belief) (ha : B.a = 0) (hd : B.d = 0) (hw : B.w = 0) (m : Move) :
      B.mass f m = B.r * (f (some .request)).weights m := by
    simp only [Belief.mass, ha, hd, hw]
    ring
  induction n with
  | zero =>
    intro k
    obtain ⟨ha, hd, hr, hw, hp⟩ := belief_nonneg f k.length
    have h₀ : (belief f k.length).value f 0 k = 0 := by simp [Belief.value, gain]
    have := mul_nonneg hr (mul_nonneg hs (sub_nonneg.2 hρ))
    rw [h₀]
    refine ⟨fun _ _ _ => ?_, fun _ _ _ _ => ?_, fun _ _ _ _ _ => ?_⟩ <;> norm_num <;> linarith
  | succ n ih =>
    intro k
    obtain ⟨ha, hd, hr, hw, hp⟩ := belief_nonneg f k.length
    have hε : (0 : ℝ) < (9 / 10) ^ n := by positivity
    have hnext : belief f (k.length + 1) = (belief f k.length).step f :=
      Function.iterate_succ_apply' _ _ _
    have hfirst (k : List Move) : gain (lastAction f) (follow f) n .first [.request] k ≤
        2 * (f (some .request)).weights .packet - 1 := by
      cases n
      · simpa [gain] using hρ
      · exact le_rfl
    have ih' := ih ((belief f k.length).move :: k)
    rw [List.length_cons, hnext] at ih'
    rw [value_succ, hnext, pow_succ]
    generalize belief f k.length = B at *
    have hrs := mul_nonneg hr hs
    have hrW := mul_nonneg hr hW
    refine ⟨fun h₀ hr₀ hp₀ => ?_, fun h₁ ha₀ hd₀ hw₀ => ?_, fun h₂ ha₀ hd₀ hw₀ hrp => ?_⟩
    · have hm : B.move = .request := by simp [Belief.move, h₀]
      have h := ih'.2.1 (by simp [Belief.step, hm, h₀]) (by simp [Belief.step, hm])
        (by simp [Belief.step, hm]) (by simp [Belief.step, hm])
      rw [ite_eq_left hm, hp₀, zero_add]
      refine h.trans (le_of_eq ?_)
      have hmass : (B.step f).r + (B.step f).p = B.a + B.d + B.w := by
        simp only [Belief.step, hm, ite_true, Belief.mass, hr₀]
        linear_combination B.a * total (f none) + B.d * total (f (some .packet)) +
          B.w * total (f (some .wait))
      rw [hmass]
      ring
    · by_cases hc : 4 * B.p < B.r
      · have hm : B.move = .request := by simp [Belief.move, h₁, hc]
        have h := ih'.2.2 (by simp [Belief.step, hm, h₁]) (by simp [Belief.step, hm])
          (by simp [Belief.step, hm]) (by simp [Belief.step, hm]) (by
            simp only [Belief.step, hm, ite_true, hmr B ha₀ hd₀ hw₀]
            nlinarith)
        rw [ite_eq_left hm]
        simp only [Belief.step, hm, ite_true, hmr B ha₀ hd₀ hw₀] at h ⊢
        generalize (Belief.value f _ n _) = V at *
        generalize (f (some .request)).weights .packet = T at *
        generalize (f (some .request)).weights .request = q at *
        generalize (f (some .request)).weights .wait = W at *
        have hW' : W = 1 - T - q := by linarith
        subst hW'
        have e₁ : q + q * (q * (2 * T - 1)) ≤ 1 / 2 := by
          have : q * (2 * T - 1) ≤ (1 - T) * (2 * T - 1) :=
            mul_le_mul_of_nonneg_right (by linarith) (by linarith)
          nlinarith [mul_nonneg (sub_nonneg.2 hρ) (show (0 : ℝ) ≤ 1 - T by linarith)]
        have e₂ := mul_le_mul_of_nonneg_left e₁ hr
        nlinarith [mul_nonneg hε.le hp]
      · have hm : B.move = .packet := by simp [Belief.move, h₁, hc]
        have h := ih'.1 (by simp [Belief.step, hm]) (by simp [Belief.step, hm])
          (by simp [Belief.step, hm])
        have hg := mul_le_mul_of_nonneg_left (hfirst (.packet :: k)) hrs
        rw [ite_eq_right (by simp [hm]), ite_eq_left hm]
        simp only [Belief.step, hm, reduceCtorEq, ite_false, hmr B ha₀ hd₀ hw₀] at h ⊢
        generalize (Belief.value f _ n _) = V at *
        generalize gain _ _ _ _ _ _ = G at *
        generalize (f (some .request)).weights .packet = T at *
        generalize (f (some .request)).weights .request = q at *
        generalize (f (some .request)).weights .wait = W at *
        have hW' : W = 1 - T - q := by linarith
        subst hW'
        have e₁ : q * (2 * T - 1 + 1 / 10) ≤ 9 / 40 := by
          have : q * (2 * T - 1 + 1 / 10) ≤ (1 - T) * (2 * T - 1 + 1 / 10) :=
            mul_le_mul_of_nonneg_right (by linarith) (by linarith)
          nlinarith [sq_nonneg (T - 29 / 40)]
        have e₂ := mul_le_mul_of_nonneg_left e₁ hr
        nlinarith [mul_nonneg hε.le hrs, mul_nonneg hε.le (sub_nonneg.2 (not_lt.1 hc)),
          mul_nonneg hε.le hr]
    · have hm : B.move = .packet := by simp [Belief.move, h₂]
      have h := ih'.1 (by simp [Belief.step, hm]) (by simp [Belief.step, hm])
        (by simp [Belief.step, hm])
      have hg := mul_le_mul_of_nonneg_left (hfirst (.packet :: k)) hrs
      rw [ite_eq_right (by simp [hm]), ite_eq_left hm]
      simp only [Belief.step, hm, reduceCtorEq, ite_false, hmr B ha₀ hd₀ hw₀] at h ⊢
      generalize (Belief.value f _ n _) = V at *
      generalize gain _ _ _ _ _ _ = G at *
      generalize (f (some .request)).weights .packet = T at *
      generalize (f (some .request)).weights .request = q at *
      generalize (f (some .request)).weights .wait = W at *
      have hW' : W = 1 - T - q := by linarith
      subst hW'
      nlinarith [mul_nonneg hε.le hrs, mul_nonneg hε.le (sub_nonneg.2 hrp), mul_nonneg hε.le hr,
        mul_nonneg hr (show (0 : ℝ) ≤ 1 - q by linarith)]

/-- If a request is mostly not followed by a packet, then the first user gains nothing from a second
user that only sends packets from now on. -/
private theorem gain_nonpos (hρ : 2 * (f (some .request)).weights .packet ≤ 1) {τ : Plan}
    (hτ : ∀ b k, τ (b :: k) = .single .packet) (n : ℕ) :
    ∀ h b k, gain (lastAction f) τ n .free h (b :: k) ≤ 0 := by
  induction n with
  | zero => exact fun _ _ _ => le_rfl
  | succ n ih =>
    intro h b k
    have hfirst (k : List Move) : gain (lastAction f) τ n .first (.request :: h) k ≤ 0 := by
      cases n
      · exact le_rfl
      · exact sub_nonpos.2 hρ
    have h₀ (a : Move) := (lastAction f h).weights_nonneg a
    simp only [gain, hτ, sum_move, StdSimplex.weights_single, Finsupp.single_apply, next,
      reduceCtorEq, ite_true, ite_false, zero_mul, one_mul, add_zero]
    have h₁ := mul_nonpos_of_nonneg_of_nonpos (h₀ .packet) (ih (.packet :: h) .packet (b :: k))
    have h₂ := mul_nonpos_of_nonneg_of_nonpos (h₀ .request) (hfirst (.packet :: b :: k))
    have h₃ := mul_nonpos_of_nonneg_of_nonpos (h₀ .wait) (ih (.wait :: h) .packet (b :: k))
    linarith

/-- **The last action is not enough.** If the plan of the first user only depends on its last
action, then the second user has a plan such that the first user loses at least a fixed amount
`δ > 0` in all rounds that are long enough. So no such plan is optimal.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), Section
9.5.1. -/
theorem exists_gain_le_of_lastAction :
    ∃ τ : Plan, ∃ δ > 0, ∀ᶠ n in atTop, gain (lastAction f) τ n .free [] [] ≤ -δ := by
  rcases lt_or_ge (2 * (f (some .request)).weights .packet) 1 with hρ | hρ
  · have h₁ := total (f none)
    have h₀ (a : Move) := (f none).weights_nonneg a
    rcases le_or_gt ((f none).weights .request) (1 / 2) with hq | hq
    · let τ : Plan := fun k => if k = [] then .single .request else .single .packet
      refine ⟨τ, 1 / 2, by norm_num, eventually_atTop.2 ⟨2, fun n hn => ?_⟩⟩
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
      have h₂ := mul_nonpos_of_nonneg_of_nonpos (h₀ .request) (gain_nonpos f hρ.le (τ := τ)
        (fun b k => ite_eq_right (List.cons_ne_nil b k)) (n + 1) [.request] .request [])
      have h₃ (h : List Move) : gain (lastAction f) τ (n + 1) .second h [.request] = -1 := by
        simp only [gain, τ, reduceCtorEq, ite_false, StdSimplex.weights_single,
          Finsupp.single_eq_same]
        norm_num
      have h₄ : gain (lastAction f) τ (n + 2) .free [] [] =
          (f none).weights .packet * gain (lastAction f) τ (n + 1) .second [.packet] [.request] +
          (f none).weights .request * gain (lastAction f) τ (n + 1) .free [.request] [.request] +
          (f none).weights .wait * gain (lastAction f) τ (n + 1) .second [.wait] [.request] := by
        rw [gain, sum_move]
        simp [τ, sum_move, next, lastAction]
      rw [h₄, h₃, h₃]
      linarith
    · let τ : Plan := fun _ => .single .packet
      refine ⟨τ, (1 - 2 * (f (some .request)).weights .packet) / 2, by linarith,
        eventually_atTop.2 ⟨2, fun n hn => ?_⟩⟩
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
      have h₂ (a : Move) := mul_nonpos_of_nonneg_of_nonpos (h₀ a)
        (gain_nonpos f hρ.le (τ := τ) (fun _ _ => rfl) (n + 1) [a] .packet [])
      have h₄ : gain (lastAction f) τ (n + 2) .free [] [] =
          (f none).weights .packet * gain (lastAction f) τ (n + 1) .free [.packet] [.packet] +
          (f none).weights .request * (2 * (f (some .request)).weights .packet - 1) +
          (f none).weights .wait * gain (lastAction f) τ (n + 1) .free [.wait] [.packet] := by
        rw [gain, sum_move]
        simp only [τ, StdSimplex.weights_single, Finsupp.single_apply, sum_move, next, lastAction,
          reduceCtorEq, ite_true, ite_false, zero_mul, one_mul, add_zero, List.head?_nil]
        rfl
      rw [h₄]
      nlinarith [h₂ .packet, h₂ .wait]
  · refine ⟨follow f, 1 / 20, by norm_num, ?_⟩
    have h : Tendsto (fun n : ℕ => (9 / 10 : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    filter_upwards [h.eventually_lt_const (show (0 : ℝ) < 1 / 40 by norm_num)] with n hn
    have h₁ := (value_le f hρ n []).1 rfl rfl rfl
    have h₂ : (belief f 0).value f n [] = gain (lastAction f) (follow f) n .free [] [] := by
      simp [Belief.value, belief]
    have h₃ : (belief f 0).a + (belief f 0).d + (belief f 0).w = 1 := by simp [belief]
    rw [List.length_nil, h₂, h₃] at h₁
    linarith

end LastAction

end

end GameTheoryLib.Examples.ServerRequests
