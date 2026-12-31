module

public import GameTheoryLib.NormalForm.MixedStrategy
public import Mathlib.Order.Filter.AtTopBot.Defs

import Mathlib.Analysis.SpecificLimits.Basic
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
  (`exists_gain_le_of_lastAction` in `ServerRequestsLastAction`).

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
theorem gain_congr {σ τ : Plan} {R Q : List Move → List Move → Prop}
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

/-- A sum over the three moves. -/
theorem sum_move (f : Move → ℝ) : ∑ a, f a = f .packet + f .request + f .wait := by
  have : (Finset.univ : Finset Move) = {.packet, .request, .wait} := rfl
  rw [this, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    add_assoc]

/-- The probabilities of the three moves have the sum one. -/
theorem total (p : MixedStrategy Move) :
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
theorem gain_second (σ τ : Plan) (n : ℕ) (h h' k : List Move) :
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

end

end GameTheoryLib.Examples.ServerRequests
