module

public import GameTheoryLib.NormalForm.MixedStrategy
public import Mathlib.Order.Filter.AtTopBot.Defs

import GameTheoryLib.MathlibExtras.StdSimplex
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two users ask the same server

Two users share a server. In each time slot, a user can send a request, send a packet, or wait. If
exactly one user sends a request in a free slot, then the server waits for its packet in the next
slot. If the packet comes, then this user wins `1`. If not, then it loses `1`. The other user gets
the opposite. After this, the round ends. If both users send a request, then the server stays free,
and nobody is told. So after a request, a user does not know if the server waits for its packet.

A plan can depend on all own earlier actions. We study one round.

* The plan `twoStep` looks at the last two actions. After two requests, it sends a packet. After one
  request, it sends a packet or a request with the probability `1/2` each. In all other cases, it
  sends a packet with the probability `1/3` and a request with the probability `2/3`. Against each
  plan of the other user, its expected gain in the first `n` slots is at least `-(3/4)^n`
  (`neg_pow_le_gain_twoStep`). So the value of a long round is as close to zero as we want, and this
  plan is optimal for both users up to a small error (`value_zero`).
* The last action is not enough. If a plan only depends on the last action, then the other user has
  a plan such that the first user loses a fixed amount in all rounds that are long enough
  (`exists_gain_le_of_lastAction`).

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), Section
9.5.1. The book has the results without proofs.
-/

namespace GameTheoryLib.Examples.ServerRequests

public section

open Convexity Filter MathlibExtras
open scoped Topology

/-- What a user does in one slot. -/
inductive Move
  /-- Send a packet. -/
  | packet
  /-- Send a request. -/
  | request
  /-- Do nothing. -/
  | wait
  deriving DecidableEq

instance : Fintype Move where
  elems := {.packet, .request, .wait}
  complete a := by cases a <;> simp

/-- The server is free, or it waits for the packet of one user. -/
inductive Server
  /-- The server is free. -/
  | free
  /-- The server waits for the packet of the first user. -/
  | first
  /-- The server waits for the packet of the second user. -/
  | second

/-- A plan gives the probabilities of the actions after each list of own earlier actions. The last
action is at the head of the list. -/
abbrev Plan := List Move → MixedStrategy Move

/-- The state of a free server after one slot. -/
@[expose]
def next : Move → Move → Server
  | .request, .request => .free
  | .request, _ => .first
  | _, .request => .second
  | _, _ => .free

/-- The expected gain of the first user in the next `n` slots of the round. The lists are the
earlier actions of the users. -/
@[expose]
noncomputable def gain (σ τ : Plan) : ℕ → Server → List Move → List Move → ℝ
  | 0, _, _, _ => 0
  | n + 1, .free, h, k => ∑ b, (τ k).weights b * ∑ a, (σ h).weights a *
      gain σ τ n (next a b) (a :: h) (b :: k)
  | _ + 1, .first, h, _ => 2 * (σ h).weights .packet - 1
  | _ + 1, .second, _, k => 1 - 2 * (τ k).weights .packet

/-- **Both users have the same position.** The gain of one user is the loss of the other. -/
theorem gain_swap (σ τ : Plan) (n : ℕ) (h k : List Move) :
    gain τ σ n .free k h = -gain σ τ n .free h k := by
  have key : ∀ n (h k : List Move), gain τ σ n .free k h = -gain σ τ n .free h k ∧
      gain τ σ n .second k h = -gain σ τ n .first h k ∧
      gain τ σ n .first k h = -gain σ τ n .second h k := by
    intro n
    induction n with
    | zero => simp [gain]
    | succ n ih =>
      intro h k
      refine ⟨?_, by simp only [gain]; ring, by simp only [gain]; ring⟩
      simp only [gain, Finset.mul_sum, ← Finset.sum_neg_distrib]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
      have h₁ : gain τ σ n (next b a) (b :: k) (a :: h) =
          -gain σ τ n (next a b) (a :: h) (b :: k) := by
        cases a <;> cases b <;> simp only [next, ih]
      rw [h₁]
      ring
  exact (key n h k).1

/-- If two lists lead to the same behavior now and later, then they give the same gain. -/
private theorem gain_congr {σ τ : Plan} {R Q : List Move → List Move → Prop}
    (hσ : ∀ h h', R h h' → σ h = σ h') (hR : ∀ h h' a, R h h' → R (a :: h) (a :: h'))
    (hτ : ∀ k k', Q k k' → τ k = τ k') (hQ : ∀ k k' b, Q k k' → Q (b :: k) (b :: k')) (n : ℕ) :
    ∀ s h h' k k', R h h' → Q k k' → gain σ τ n s h k = gain σ τ n s h' k' := by
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro s h h' k k' hh hk
    cases s
    · simp only [gain, hσ _ _ hh, hτ _ _ hk]
      exact Finset.sum_congr rfl fun b _ => congrArg _ (Finset.sum_congr rfl fun a _ =>
        congrArg _ (ih _ _ _ _ _ (hR _ _ a hh) (hQ _ _ b hk)))
    · simp only [gain, hσ _ _ hh]
    · simp only [gain, hτ _ _ hk]

private theorem sum_move (f : Move → ℝ) : ∑ a, f a = f .packet + f .request + f .wait := by
  have : (Finset.univ : Finset Move) = {.packet, .request, .wait} := rfl
  rw [this, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    add_assoc]

private theorem total (p : MixedStrategy Move) :
    p.weights .packet + p.weights .request + p.weights .wait = 1 := by
  rw [← sum_move, StdSimplex.total_of_fintype]

/-! ### A plan with two steps of memory -/

/-- Send a packet with the probability `q`, and a request otherwise. -/
noncomputable def packetOrRequest (q : ℝ) (h₀ : 0 ≤ q) (h₁ : q ≤ 1) : MixedStrategy Move where
  weights := Finsupp.equivFunOnFinite.symm fun
    | .packet => q
    | .request => 1 - q
    | .wait => 0
  nonneg a := by
    cases a
    · exact h₀
    · exact sub_nonneg.2 h₁
    · exact le_rfl
  total := by
    rw [Finsupp.sum_fintype _ _ fun _ => rfl, sum_move]
    change q + (1 - q) + 0 = 1
    ring

/-- The probabilities of `packetOrRequest`. -/
theorem packetOrRequest_weights {q : ℝ} (h₀ : 0 ≤ q) (h₁ : q ≤ 1) (a : Move) :
    (packetOrRequest q h₀ h₁).weights a =
      match a with
      | .packet => q
      | .request => 1 - q
      | .wait => 0 := by
  cases a <;> rfl

/-- After two requests, send a packet. After one request, send a packet with the probability `1/2`.
In all other cases, send a packet with the probability `1/3`. If the user sends no packet, then it
sends a request. -/
noncomputable def twoStep : Plan
  | .request :: .request :: _ => packetOrRequest 1 zero_le_one le_rfl
  | .request :: _ => packetOrRequest (1 / 2) (by norm_num) (by norm_num)
  | _ => packetOrRequest (1 / 3) (by norm_num) (by norm_num)

/-- The plan only depends on the last two actions. -/
theorem twoStep_eq_of_take {h h' : List Move} (hh : h.take 2 = h'.take 2) :
    twoStep h = twoStep h' := by
  rcases h with _ | ⟨a, _ | ⟨b, h⟩⟩ <;> rcases h' with _ | ⟨a', _ | ⟨b', h'⟩⟩ <;>
    simp only [List.take_nil, List.take_succ_cons, List.take_zero, List.cons.injEq,
      reduceCtorEq, and_false, and_true] at hh
  · rfl
  · rw [hh]
  · obtain ⟨rfl, rfl⟩ := hh
    cases a <;> cases b <;> rfl

/-- What the plan `twoStep` has to remember: the number of requests since the last other action, up
to two. -/
private def memory : List Move → Fin 3
  | .request :: .request :: _ => 2
  | .request :: _ => 1
  | _ => 0

private theorem memory_cons {h h' : List Move} (hh : memory h = memory h') (a : Move) :
    memory (a :: h) = memory (a :: h') := by
  have key (h : List Move) : memory (.request :: h) = if memory h = 0 then 1 else 2 := by
    rcases h with _ | ⟨b, _ | ⟨c, h⟩⟩
    · rfl
    · cases b <;> rfl
    · cases b <;> cases c <;> rfl
  cases a
  · rfl
  · rw [key, key, hh]
  · rfl

private theorem twoStep_eq {h h' : List Move} (hh : memory h = memory h') :
    twoStep h = twoStep h' := by
  have key (h : List Move) : twoStep h = if memory h = 2 then packetOrRequest 1 zero_le_one le_rfl
      else if memory h = 1 then packetOrRequest (1 / 2) (by norm_num) (by norm_num)
      else packetOrRequest (1 / 3) (by norm_num) (by norm_num) := by
    rcases h with _ | ⟨b, _ | ⟨c, h⟩⟩
    · rfl
    · cases b <;> rfl
    · cases b <;> cases c <;> rfl
  rw [key, key, hh]

private theorem gain_twoStep_congr (τ : Plan) (n : ℕ) (s : Server) {h h' : List Move}
    (hh : memory h = memory h') (k : List Move) :
    gain twoStep τ n s h k = gain twoStep τ n s h' k :=
  gain_congr (R := fun h h' => memory h = memory h') (Q := Eq) (fun _ _ => twoStep_eq)
    (fun _ _ a h => memory_cons h a) (fun _ _ h => by rw [h]) (fun _ _ _ h => by rw [h]) n s h h'
    k k hh rfl

private theorem weights_nil (a : Move) : (twoStep []).weights a =
    match a with | .packet => 1 / 3 | .request => 2 / 3 | .wait => 0 := by
  change (packetOrRequest (1 / 3) (by norm_num) (by norm_num)).weights a = _
  rw [packetOrRequest_weights]
  cases a <;> norm_num

private theorem weights_one (a : Move) : (twoStep [.request]).weights a =
    match a with | .packet => 1 / 2 | .request => 1 / 2 | .wait => 0 := by
  change (packetOrRequest (1 / 2) (by norm_num) (by norm_num)).weights a = _
  rw [packetOrRequest_weights]
  cases a <;> norm_num

private theorem weights_two (a : Move) : (twoStep [.request, .request]).weights a =
    match a with | .packet => 1 | .request => 0 | .wait => 0 := by
  change (packetOrRequest 1 zero_le_one le_rfl).weights a = _
  rw [packetOrRequest_weights]
  cases a <;> norm_num

/-- The server waits for the second user. Then the list of the first user does not matter. -/
private theorem gain_second (σ τ : Plan) (n : ℕ) (h h' k : List Move) :
    gain σ τ n .second h k = gain σ τ n .second h' k := by
  cases n <;> rfl

/-- The main estimate. The numbers `wA`, `wB` and `wC` are the probabilities that the server is free
and that the first user has made `0`, `1` or `2` requests in a row. The server waits for the second
user with the probability `p`. -/
private theorem le_gain_sum (τ : Plan) (n : ℕ) : ∀ (k : List Move) (wA wB wC p : ℝ), 0 ≤ wA →
    0 ≤ wB → 0 ≤ wC → wB + wC ≤ 2 * p →
      -p + wB / 2 - (3 / 4) ^ n * (wA + wB + 4 / 3 * wC) ≤
        wA * gain twoStep τ n .free [] k + wB * gain twoStep τ n .free [.request] k +
          wC * gain twoStep τ n .free [.request, .request] k +
            p * gain twoStep τ n .second [] k := by
  induction n with
  | zero =>
    intro k wA wB wC p hA hB hC hp
    simp only [gain, mul_zero, add_zero, pow_zero, one_mul]
    linarith
  | succ n ih =>
    intro k wA wB wC p hA hB hC hp
    have hε : (0 : ℝ) < (3 / 4) ^ n := by positivity
    have hm₁ : gain twoStep τ n .free [.packet] = gain twoStep τ n .free [] :=
      funext fun k => gain_twoStep_congr τ n _ (by rfl) k
    have hm₂ : gain twoStep τ n .free [.packet, .request] = gain twoStep τ n .free [] :=
      funext fun k => gain_twoStep_congr τ n _ (by rfl) k
    have hm₃ : gain twoStep τ n .free [.packet, .request, .request] = gain twoStep τ n .free [] :=
      funext fun k => gain_twoStep_congr τ n _ (by rfl) k
    have hs₁ : gain twoStep τ n .second [.packet] = gain twoStep τ n .second [] :=
      funext fun k => gain_second _ _ _ _ _ k
    have hs₂ : gain twoStep τ n .second [.packet, .request] = gain twoStep τ n .second [] :=
      funext fun k => gain_second _ _ _ _ _ k
    have hs₃ : gain twoStep τ n .second [.packet, .request, .request] =
        gain twoStep τ n .second [] := funext fun k => gain_second _ _ _ _ _ k
    have hf₁ (k : List Move) : gain twoStep τ n .first [.request] k = 0 := by
      cases n
      · rfl
      · simp only [gain, weights_one]
        norm_num
    have hquiet (b : Move) : -((3 / 4) ^ n * (wA / 3 + wB / 2 + wC)) ≤
        (wA / 3 + wB / 2 + wC) * gain twoStep τ n .free [] (b :: k) := by
      have := ih (b :: k) (wA / 3 + wB / 2 + wC) 0 0 0 (by positivity) le_rfl le_rfl (by norm_num)
      linarith
    -- If nobody asks alone from now on, then a lonely request after another request wins, if the
    -- round still has a slot.
    have hbound (b : Move) : wB / 2 - (3 / 4) ^ n * (3 / 4) * (wA + wB + 4 / 3 * wC) ≤
        (wA / 3 + wB / 2 + wC) * gain twoStep τ n .free [] (b :: k) +
          wB / 2 * gain twoStep τ n .first [.request, .request] (b :: k) := by
      have h := hquiet b
      rcases n with _ | n
      · simp only [gain, pow_zero]
        linarith
      · have hf : gain twoStep τ (n + 1) .first [.request, .request] (b :: k) = 1 := by
          simp only [gain, weights_two]
          norm_num
        rw [hf]
        nlinarith [mul_nonneg hε.le hA, mul_nonneg hε.le hB, mul_nonneg hε.le hC]
    have hreq := ih (.request :: k) 0 (2 / 3 * wA) (wB / 2) (wA / 3 + wB / 2 + wC) le_rfl
      (by positivity) (by positivity) (by linarith)
    simp only [gain, sum_move, weights_nil, weights_one, weights_two, next, hm₁, hm₂, hm₃, hs₁, hs₂,
      hs₃, hf₁]
    have h₁ := total (τ k)
    have hp₀ := (τ k).weights_nonneg .packet
    have hr₀ := (τ k).weights_nonneg .request
    have hw₀ := (τ k).weights_nonneg .wait
    rw [pow_succ]
    -- Each action of the second user gives at least the left side.
    have t₁ : -p + wB / 2 - (3 / 4) ^ n * (3 / 4) * (wA + wB + 4 / 3 * wC) ≤
        (wA / 3 + wB / 2 + wC) * gain twoStep τ n .free [] (.packet :: k) +
          wB / 2 * gain twoStep τ n .first [.request, .request] (.packet :: k) - p := by
      linarith [hbound .packet]
    have t₂ : -p + wB / 2 - (3 / 4) ^ n * (3 / 4) * (wA + wB + 4 / 3 * wC) ≤
        (wA / 3 + wB / 2 + wC) * gain twoStep τ n .free [] (.wait :: k) +
          wB / 2 * gain twoStep τ n .first [.request, .request] (.wait :: k) + p := by
      linarith [hbound .wait]
    have t₃ : -p + wB / 2 - (3 / 4) ^ n * (3 / 4) * (wA + wB + 4 / 3 * wC) ≤
        2 / 3 * wA * gain twoStep τ n .free [.request] (.request :: k) +
          wB / 2 * gain twoStep τ n .free [.request, .request] (.request :: k) +
            (wA / 3 + wB / 2 + wC) * gain twoStep τ n .second [] (.request :: k) + p := by
      nlinarith [mul_nonneg hε.le hA, mul_nonneg hε.le hB, mul_nonneg hε.le hC]
    have h₂ := mul_le_mul_of_nonneg_left t₁ hp₀
    have h₃ := mul_le_mul_of_nonneg_left t₂ hw₀
    have h₄ := mul_le_mul_of_nonneg_left t₃ hr₀
    generalize (-p + wB / 2 - (3 / 4) ^ n * (3 / 4) * (wA + wB + 4 / 3 * wC)) = L at *
    have h₅ : L = L * ((τ k).weights .packet + (τ k).weights .request + (τ k).weights .wait) := by
      rw [h₁, mul_one]
    rw [h₅]
    have h₆ : (τ k).weights .packet = 1 - (τ k).weights .request - (τ k).weights .wait := by
      linarith
    have h₇ : p * (1 - 2 * (τ k).weights .packet) =
        p * ((τ k).weights .request + (τ k).weights .wait - (τ k).weights .packet) := by
      rw [← h₁]
      ring
    rw [h₇]
    linarith

/-- **The plan with two steps of memory is safe.** Against each plan of the other user, the expected
gain in the first `n` slots is at least `-(3/4)^n`. -/
theorem neg_pow_le_gain_twoStep (τ : Plan) (n : ℕ) :
    -(3 / 4) ^ n ≤ gain twoStep τ n .free [] [] := by
  have := le_gain_sum τ n [] 1 0 0 0 zero_le_one le_rfl le_rfl (by norm_num)
  linarith

/-- If both users have the plan `twoStep`, then nobody gains. -/
theorem gain_twoStep_self (n : ℕ) : gain twoStep twoStep n .free [] [] = 0 := by
  have := gain_swap twoStep twoStep n [] []
  linarith

/-- **The value of the round is zero.** With the plan `twoStep`, each user can make sure that it
loses at most `ε`, in all rounds that are long enough. If both users have this plan, then nobody
gains (`gain_twoStep_self`). So this is an equilibrium up to `ε`.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), Section
9.5.1, equation (9.62). In the first slot, the printed probabilities are `1/2`, `2/3` and `0`. They
do not add up to one. We use `1/3`, `2/3` and `0`. -/
theorem value_zero {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ τ : Plan,
    -ε ≤ gain twoStep τ n .free [] [] ∧ gain τ twoStep n .free [] [] ≤ ε := by
  have h : Tendsto (fun n : ℕ => (3 / 4 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  filter_upwards [h.eventually_lt_const hε] with n hn τ
  have h₁ := neg_pow_le_gain_twoStep τ n
  refine ⟨by linarith, ?_⟩
  rw [gain_swap]
  linarith

/-! ### Only the last action -/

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
