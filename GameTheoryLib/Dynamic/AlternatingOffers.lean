module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.UnitInterval

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bargaining with alternating offers

Two players share one unit. They make offers in turn, and the other player accepts or rejects. If an
offer is rejected, the next round starts, and there can be infinitely many rounds. Player `i`
multiplies later payoffs by a factor `δ i < 1` per round. Without an agreement both get nothing.

Rubinstein's theorem: there is exactly one subgame-perfect equilibrium. The first offer is accepted.
A player who makes an offer gets `(1 - δ j) / (1 - δ i * δ j)`, where `j` is the other player. So it
pays to be patient. If the time between two offers goes to zero, then the shares are inversely
proportional to the discount rates.

The proof of uniqueness is by Shaked and Sutton. It compares the largest and the smallest payoff
that a player can get as the one who makes an offer.
-/

namespace GameTheoryLib.AlternatingOffers

open Filter Set
open scoped Topology

@[expose] public section

/-- An offer is the share of the other player, between zero and one. -/
abbrev Offer : Type := unitInterval

/-- The player who makes the next offer. A history lists the rejected offers, the last one first.
Player `true` makes the first offer. -/
def proposer : List Offer → Bool
  | [] => true
  | _ :: h => !proposer h

/-- The plans of both players for all histories. Player `i` controls the offers after the histories
`h` with `proposer h = i`, and the answers after all other histories. -/
structure Profile where
  /-- The share that is offered to the other player. -/
  offer : List Offer → Offer
  /-- Whether the other player accepts an offer. -/
  accept : List Offer → Offer → Prop

/-- What player `i` gets if the offer `x` after the history `h` is accepted. -/
noncomputable def share (h : List Offer) (x : Offer) (i : Bool) : ℝ :=
  if proposer h = i then 1 - x else x

namespace Profile

variable (σ : Profile)

/-- The history after `n` more rejections, if both players follow their plans from `h` on. -/
def history (σ : Profile) (h : List Offer) : ℕ → List Offer
  | 0 => h
  | n + 1 => σ.offer (history σ h n) :: history σ h n

/-- The offer in round `n` after the history `h` is accepted. -/
def AcceptsAt (h : List Offer) (n : ℕ) : Prop := σ.accept (σ.history h n) (σ.offer (σ.history h n))

open Classical in
/-- The payoff of player `i` if both follow their plans from the history `h` on, in units of the
present round. -/
noncomputable def value (δ : Bool → ℝ) (h : List Offer) (i : Bool) : ℝ :=
  if hn : ∃ n, σ.AcceptsAt h n then
    δ i ^ Nat.find hn * share (σ.history h (Nat.find hn)) (σ.offer (σ.history h (Nat.find hn))) i
  else 0

open Classical in
/-- The payoff of player `i` if the offer after the history `h` is `x`, and both follow their plans
from the answer on. -/
noncomputable def valueAfter (δ : Bool → ℝ) (h : List Offer) (x : Offer) (i : Bool) : ℝ :=
  if σ.accept h x then share h x i else δ i * σ.value δ (x :: h) i

/-- The plans `τ` differ from `σ` only in the decisions of player `i`. -/
def IsDeviation (i : Bool) (τ : Profile) : Prop :=
  (∀ h, proposer h ≠ i → τ.offer h = σ.offer h) ∧
    ∀ h, proposer h = i → ∀ x, τ.accept h x ↔ σ.accept h x

/-- A **subgame-perfect equilibrium**: after every history and after every offer, no player gains by
a deviation. -/
def IsSubgamePerfect (δ : Bool → ℝ) : Prop :=
  ∀ i τ, σ.IsDeviation i τ → ∀ h, τ.value δ h i ≤ σ.value δ h i ∧
    ∀ x, τ.valueAfter δ h x i ≤ σ.valueAfter δ h x i

end Profile

/-- The share of player `i` in the equilibrium if player `i` makes the offer. -/
noncomputable def proposerShare (δ : Bool → ℝ) (i : Bool) : ℝ := (1 - δ !i) / (1 - δ i * δ !i)

/-- The plans in Rubinstein's equilibrium: offer the other player as much as they get by waiting,
and accept if the offer is at least as good as waiting. -/
noncomputable def equilibrium (δ : Bool → ℝ) : Profile where
  offer h := projIcc 0 1 zero_le_one (δ (!proposer h) * proposerShare δ !proposer h)
  accept h x := δ (!proposer h) * proposerShare δ (!proposer h) ≤ x

variable {δ : Bool → ℝ} {σ τ : Profile} {h : List Offer} {x : Offer} {i : Bool}

theorem share_nonneg : 0 ≤ share h x i := by
  rw [share]
  split
  · exact sub_nonneg.2 x.2.2
  · exact x.2.1

theorem share_le_one : share h x i ≤ 1 := by
  rw [share]
  split
  · exact sub_le_self _ x.2.1
  · exact x.2.2

theorem share_add_share : share h x i + share h x (!i) = 1 := by
  cases i <;> cases hp : proposer h <;> simp [share, hp]

namespace Profile

private theorem history_cons (n : ℕ) :
    σ.history h (n + 1) = σ.history (σ.offer h :: h) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [history, ih, history]

private theorem acceptsAt_succ (n : ℕ) :
    σ.AcceptsAt h (n + 1) ↔ σ.AcceptsAt (σ.offer h :: h) n := by
  rw [AcceptsAt, history_cons, AcceptsAt]

/-- The payoff can be computed one round at a time. -/
theorem value_eq : σ.value δ h i = σ.valueAfter δ h (σ.offer h) i := by
  classical
  by_cases h₀ : σ.accept h (σ.offer h)
  · have hn : ∃ n, σ.AcceptsAt h n := ⟨0, h₀⟩
    have hf : Nat.find hn = 0 := (Nat.find_eq_zero hn).2 h₀
    rw [value, dite_eq_left hn, hf, valueAfter, ite_eq_left h₀, pow_zero, one_mul]
    rfl
  · rw [valueAfter, ite_eq_right h₀, value, value]
    by_cases hn : ∃ n, σ.AcceptsAt h n
    · have hn' : ∃ n, σ.AcceptsAt h (n + 1) := by
        obtain ⟨n, hn⟩ := hn
        cases n with
        | zero => exact absurd hn h₀
        | succ n => exact ⟨n, hn⟩
      have hn'' : ∃ n, σ.AcceptsAt (σ.offer h :: h) n := by
        simpa only [acceptsAt_succ] using hn'
      have hf : Nat.find hn = Nat.find hn'' + 1 := by
        rw [Nat.find_comp_succ hn hn' h₀]
        congr 2
        exact funext fun n => propext (acceptsAt_succ n)
      rw [dite_eq_left hn, dite_eq_left hn'', hf, history_cons, pow_succ]
      ring
    · have hn' : ¬ ∃ n, σ.AcceptsAt (σ.offer h :: h) n := fun ⟨n, hn'⟩ =>
        hn ⟨n + 1, (acceptsAt_succ n).2 hn'⟩
      rw [dite_eq_right hn, dite_eq_right hn', mul_zero]

theorem value_nonneg (hδ : ∀ i, 0 ≤ δ i) : 0 ≤ σ.value δ h i := by
  rw [value]
  split
  · exact mul_nonneg (pow_nonneg (hδ i) _) share_nonneg
  · exact le_rfl

/-- The players cannot share more than one unit. -/
theorem value_add_value_le (hδ : ∀ i, 0 ≤ δ i) (hδ' : ∀ i, δ i < 1) :
    σ.value δ h i + σ.value δ h (!i) ≤ 1 := by
  rw [value, value]
  split
  · refine (add_le_add
      (mul_le_of_le_one_left share_nonneg (pow_le_one₀ (hδ i) (hδ' i).le))
      (mul_le_of_le_one_left share_nonneg (pow_le_one₀ (hδ !i) (hδ' !i).le))).trans ?_
    exact share_add_share.le
  · simp

theorem value_le_one (hδ : ∀ i, 0 ≤ δ i) (hδ' : ∀ i, δ i < 1) : σ.value δ h i ≤ 1 :=
  (le_add_of_nonneg_right (value_nonneg hδ)).trans (value_add_value_le (i := i) hδ hδ')

open Classical in
/-- Only the decisions from now on matter. -/
private theorem value_congr (hoff : ∀ h', h.length ≤ h'.length → τ.offer h' = σ.offer h')
    (hacc : ∀ h', h.length ≤ h'.length → τ.accept h' = σ.accept h') :
    τ.value δ h i = σ.value δ h i := by
  have hlen (n : ℕ) : (σ.history h n).length = h.length + n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [history, List.length_cons, ih, add_assoc]
  have hh (n : ℕ) : τ.history h n = σ.history h n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [history, history, ih, hoff _ (by rw [hlen]; exact Nat.le_add_right _ _)]
  have hle (n : ℕ) : h.length ≤ (σ.history h n).length := (hlen n).symm ▸ Nat.le_add_right _ _
  have ha : τ.AcceptsAt h = σ.AcceptsAt h := funext fun n => by
    rw [AcceptsAt, AcceptsAt, hh, hoff _ (hle n), hacc _ (hle n)]
  have key (A B : ℕ → Prop) (hAB : A = B) (f : ℕ → ℝ) :
      (if hn : ∃ n, A n then f (Nat.find hn) else 0) =
        if hn : ∃ n, B n then f (Nat.find hn) else 0 := by
    subst hAB
    rfl
  simp only [value, hh, hoff _ (hle _)]
  exact key _ _ ha fun n => δ i ^ n * share (σ.history h n) (σ.offer (σ.history h n)) i

/-- In a subgame-perfect equilibrium, a player gets at least what any single offer gives them. -/
private theorem IsSubgamePerfect.valueAfter_le (hσ : σ.IsSubgamePerfect δ) (h : List Offer)
    (x : Offer) :
    σ.valueAfter δ h x (proposer h) ≤ σ.value δ h (proposer h) := by
  classical
  let τ : Profile := ⟨Function.update σ.offer h x, σ.accept⟩
  have hdev : σ.IsDeviation (proposer h) τ := by
    refine ⟨fun h' hh' => Function.update_of_ne (fun he => hh' (by rw [he])) _ _,
      fun _ _ _ => Iff.rfl⟩
  have hle := (hσ _ τ hdev h).1
  have hv : τ.value δ (x :: h) (proposer h) = σ.value δ (x :: h) (proposer h) :=
    value_congr (fun h' hh' => Function.update_of_ne (fun he => by
      rw [he, List.length_cons] at hh'
      exact Nat.not_succ_le_self _ hh') _ _) fun _ _ => rfl
  rw [value_eq, show τ.offer h = x from Function.update_self _ _ _, valueAfter, hv] at hle
  exact hle

/-- In a subgame-perfect equilibrium, both answers are at most as good as the planned one. -/
private theorem IsSubgamePerfect.le_valueAfter (hσ : σ.IsSubgamePerfect δ) (h : List Offer)
    (x : Offer) :
    (x : ℝ) ≤ σ.valueAfter δ h x (!proposer h) ∧
      δ (!proposer h) * σ.value δ (x :: h) (!proposer h) ≤ σ.valueAfter δ h x (!proposer h) := by
  classical
  have key (p : Prop) : (if p then share h x (!proposer h)
      else δ (!proposer h) * σ.value δ (x :: h) !proposer h) ≤
        σ.valueAfter δ h x (!proposer h) := by
    let τ : Profile := ⟨σ.offer, Function.update σ.accept h (Function.update (σ.accept h) x p)⟩
    have hdev : σ.IsDeviation (!proposer h) τ := by
      refine ⟨fun _ _ => rfl, fun h' hh' y => ?_⟩
      have hne : h' ≠ h := fun he => by simp [he] at hh'
      rw [show τ.accept h' = σ.accept h' from Function.update_of_ne hne _ _]
    have hle := (hσ _ τ hdev h).2 x
    have hv : τ.value δ (x :: h) (!proposer h) = σ.value δ (x :: h) !proposer h :=
      value_congr (fun _ _ => rfl) fun h' hh' => Function.update_of_ne (fun he => by
        rw [he, List.length_cons] at hh'
        exact Nat.not_succ_le_self _ hh') _ _
    have hacc : τ.accept h x = p := by
      rw [show τ.accept h = Function.update (σ.accept h) x p from Function.update_self _ _ _,
        Function.update_self]
    rw [valueAfter, hv, hacc] at hle
    exact hle
  have h₁ := key True
  have h₂ := key False
  rw [ite_eq_left trivial, share, ite_eq_right (by simp)] at h₁
  rw [ite_eq_right not_false] at h₂
  exact ⟨h₁, h₂⟩

end Profile

section Shares

variable (hδ : ∀ i, 0 ≤ δ i) (hδ' : ∀ i, δ i < 1)
include hδ hδ'

private theorem denom_pos (i : Bool) : 0 < 1 - δ i * δ !i :=
  sub_pos.2 ((mul_le_of_le_one_right (hδ i) (hδ' !i).le).trans_lt (hδ' i))

theorem proposerShare_pos (i : Bool) : 0 < proposerShare δ i :=
  div_pos (sub_pos.2 (hδ' _)) (denom_pos hδ hδ' i)

/-- Who makes the offer keeps what the other player does not get by waiting. -/
theorem proposerShare_eq (i : Bool) : proposerShare δ i = 1 - δ (!i) * proposerShare δ !i := by
  rw [proposerShare, proposerShare, Bool.not_not, mul_comm (δ !i) (δ i), mul_div_assoc',
    eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq (denom_pos hδ hδ' i).ne']
  ring

theorem proposerShare_le_one (i : Bool) : proposerShare δ i ≤ 1 := by
  rw [proposerShare_eq hδ hδ']
  exact sub_le_self _ (mul_nonneg (hδ _) (proposerShare_pos hδ hδ' _).le)

private theorem offer_mem (i : Bool) : δ i * proposerShare δ i ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg (hδ i) (proposerShare_pos hδ hδ' i).le,
    (mul_le_of_le_one_left (proposerShare_pos hδ hδ' i).le (hδ' i).le).trans
      (proposerShare_le_one hδ hδ' i)⟩

theorem coe_offer_equilibrium (h : List Offer) : ((equilibrium δ).offer h : ℝ) =
    δ (!proposer h) * proposerShare δ !proposer h := by
  exact congrArg Subtype.val (projIcc_of_mem zero_le_one (offer_mem hδ hδ' _))

/-- What player `i` expects in the equilibrium after the history `h`. -/
private noncomputable def bound (δ : Bool → ℝ) (h : List Offer) (i : Bool) : ℝ :=
  if proposer h = i then proposerShare δ i else δ i * proposerShare δ i

theorem value_equilibrium (h : List Offer) (i : Bool) : (equilibrium δ).value δ h i =
    if proposer h = i then proposerShare δ i else δ i * proposerShare δ i := by
  have hacc : (equilibrium δ).accept h ((equilibrium δ).offer h) :=
    (coe_offer_equilibrium hδ hδ' h).ge
  rw [Profile.value_eq, Profile.valueAfter, ite_eq_left hacc, share, coe_offer_equilibrium hδ hδ']
  split
  · next hi => rw [← hi, ← proposerShare_eq hδ hδ']
  · next hi => rw [show (!proposer h) = i from by cases i <;> cases hp : proposer h <;> simp_all]

/-- Against the equilibrium plans, no plan gives a player more than the equilibrium does. -/
private theorem value_le_of_isDeviation (hτ : (equilibrium δ).IsDeviation i τ) (h : List Offer) :
    τ.value δ h i ≤ bound δ h i := by
  have hv := (proposerShare_pos hδ hδ' i).le
  have key (n : ℕ) : ∀ h, τ.value δ h i ≤ bound δ h i + δ i ^ n := by
    induction n with
    | zero =>
      intro h
      rw [pow_zero]
      refine (Profile.value_le_one hδ hδ').trans (le_add_of_nonneg_left ?_)
      rw [bound]
      split
      · exact hv
      · exact mul_nonneg (hδ i) hv
    | succ n ih =>
      intro h
      have hpow : 0 ≤ δ i ^ (n + 1) := pow_nonneg (hδ i) _
      have hrej (x : Offer) := mul_le_mul_of_nonneg_left (ih (x :: h)) (hδ i)
      rw [Profile.value_eq, Profile.valueAfter]
      by_cases hp : proposer h = i
      · -- Player `i` makes the offer.
        have hnot : (!proposer h) ≠ i := by simp [hp]
        split
        · next ha =>
          have ha' := (hτ.2 h hp _).1 ha
          simp only [equilibrium, hp] at ha'
          rw [share, bound, ite_eq_left hp, ite_eq_left hp, proposerShare_eq hδ hδ' i]
          linarith
        · refine (hrej _).trans ?_
          rw [bound, bound, proposer, ite_eq_right hnot, ite_eq_left hp, mul_add, ← pow_succ']
          have h₁ := mul_le_of_le_one_left (mul_nonneg (hδ i) hv) (hδ' i).le
          have h₂ := mul_le_of_le_one_left hv (hδ' i).le
          linarith
      · -- Player `i` answers.
        have hnot : (!proposer h) = i := by cases i <;> cases hp' : proposer h <;> simp_all
        split
        · rw [share, bound, ite_eq_right hp, ite_eq_right hp, hτ.1 h hp,
            coe_offer_equilibrium hδ hδ', hnot]
          linarith
        · refine (hrej _).trans ?_
          rw [bound, bound, proposer, ite_eq_left hnot, ite_eq_right hp, mul_add, ← pow_succ']
  have hlim : Tendsto (fun n : ℕ => bound δ h i + δ i ^ n) atTop (𝓝 (bound δ h i + 0)) :=
    tendsto_const_nhds.add (tendsto_pow_atTop_nhds_zero_of_lt_one (hδ i) (hδ' i))
  rw [add_zero] at hlim
  exact ge_of_tendsto' hlim fun n => key n h

/-- Rubinstein's plans are a subgame-perfect equilibrium.

Reference: Binmore, Osborne & Rubinstein, *Noncooperative Models of Bargaining* (Handbook of Game
Theory, Vol. 1, 1992), §2.1, equation (2). -/
theorem isSubgamePerfect_equilibrium : (equilibrium δ).IsSubgamePerfect δ := by
  intro i τ hτ h
  have hle := value_le_of_isDeviation hδ hδ' hτ
  have heq (h : List Offer) : (equilibrium δ).value δ h i = bound δ h i :=
    value_equilibrium hδ hδ' h i
  refine ⟨(hle h).trans_eq (heq h).symm, fun x => ?_⟩
  have hrej := mul_le_mul_of_nonneg_left (hle (x :: h)) (hδ i)
  by_cases hp : proposer h = i
  · rw [Profile.valueAfter, Profile.valueAfter, heq]
    by_cases h' : (equilibrium δ).accept h x
    · rw [ite_eq_left h', ite_eq_left ((hτ.2 h hp x).2 h')]
    · rw [ite_eq_right h', ite_eq_right fun h'' => h' ((hτ.2 h hp x).1 h'')]
      exact hrej
  · have hnot : (!proposer h) = i := by cases i <;> cases hp' : proposer h <;> simp_all
    have hb : bound δ (x :: h) i = proposerShare δ i := ite_eq_left hnot
    have hacc : (equilibrium δ).accept h x ↔ δ i * proposerShare δ i ≤ x := by
      simp only [equilibrium, hnot]
    have hs : share h x i = x := ite_eq_right hp
    rw [Profile.valueAfter, Profile.valueAfter, heq, hb, hs]
    rw [hb] at hrej
    simp only [hacc]
    split <;> split
    · exact le_rfl
    · next h' => exact (not_le.1 h').le
    · next h' => exact hrej.trans h'
    · exact hrej

/-- In every subgame-perfect equilibrium, the player who makes an offer gets the same share. -/
private theorem Profile.IsSubgamePerfect.value_proposer (hσ : σ.IsSubgamePerfect δ)
    (h : List Offer) :
    σ.value δ h (proposer h) = proposerShare δ (proposer h) := by
  -- The payoffs of player `i` after all histories where `i` makes the offer.
  let V (i : Bool) : Set ℝ := {v | ∃ h, proposer h = i ∧ σ.value δ h i = v}
  have hne (i : Bool) : (V i).Nonempty := by
    cases i
    · exact ⟨_, [0], rfl, rfl⟩
    · exact ⟨_, [], rfl, rfl⟩
  have hbelow (i : Bool) : BddBelow (V i) := ⟨0, by
    rintro _ ⟨h, -, rfl⟩
    exact Profile.value_nonneg hδ⟩
  have habove (i : Bool) : BddAbove (V i) := ⟨1, by
    rintro _ ⟨h, -, rfl⟩
    exact Profile.value_le_one hδ hδ'⟩
  have hinf {h : List Offer} {i : Bool} (hp : proposer h = i) : sInf (V i) ≤ σ.value δ h i :=
    csInf_le (hbelow i) ⟨h, hp, rfl⟩
  have hsup {h : List Offer} {i : Bool} (hp : proposer h = i) : σ.value δ h i ≤ sSup (V i) :=
    le_csSup (habove i) ⟨h, hp, rfl⟩
  have hsup1 (i : Bool) : sSup (V i) ≤ 1 := csSup_le (hne i) (by
    rintro _ ⟨h, -, rfl⟩
    exact Profile.value_le_one hδ hδ')
  have hsup0 (i : Bool) : 0 ≤ sSup (V i) := by
    obtain ⟨_, h, hp, -⟩ := hne i
    exact (Profile.value_nonneg hδ).trans (hsup hp)
  -- Slightly more than waiting can give is accepted.
  have hlow (i : Bool) : 1 - δ (!i) * sSup (V !i) ≤ sInf (V i) := by
    refine le_csInf (hne i) ?_
    rintro _ ⟨h, rfl, rfl⟩
    refine le_of_forall_lt fun c hc => ?_
    have hlt : δ (!proposer h) * sSup (V !proposer h) < 1 :=
      (mul_le_of_le_one_right (hδ _) (hsup1 _)).trans_lt (hδ' _)
    obtain ⟨y, hy₁, hy₂⟩ := exists_between (lt_min hlt (lt_sub_comm.1 hc))
    let x : Offer := ⟨y, (mul_nonneg (hδ _) (hsup0 _)).trans hy₁.le,
      (hy₂.trans_le (min_le_left _ _)).le⟩
    have hacc : σ.accept h x := by
      by_contra hacc
      have h₁ := (hσ.le_valueAfter h x).1
      rw [Profile.valueAfter, ite_eq_right hacc] at h₁
      exact (h₁.trans (mul_le_mul_of_nonneg_left (hsup rfl) (hδ _))).not_gt hy₁
    have h₂ := hσ.valueAfter_le h x
    rw [Profile.valueAfter, ite_eq_left hacc, share, ite_eq_left rfl] at h₂
    exact (lt_sub_comm.1 (hy₂.trans_le (min_le_right _ _))).trans_le h₂
  -- Nobody accepts less than waiting always gives.
  have hhigh (i : Bool) : sSup (V i) ≤ 1 - δ (!i) * sInf (V !i) := by
    refine csSup_le (hne i) ?_
    rintro _ ⟨h, rfl, rfl⟩
    have hm : sInf (V !proposer h) ≤ σ.value δ (σ.offer h :: h) !proposer h := hinf rfl
    rw [Profile.value_eq, Profile.valueAfter]
    split
    · next hacc =>
      have h₁ := (hσ.le_valueAfter h (σ.offer h)).2
      rw [Profile.valueAfter, ite_eq_left hacc, share, ite_eq_right (by simp)] at h₁
      rw [share, ite_eq_left rfl]
      linarith [mul_le_mul_of_nonneg_left hm (hδ !proposer h)]
    · have h₁ := Profile.value_add_value_le (σ := σ) (h := σ.offer h :: h) (i := proposer h) hδ hδ'
      have h₂ := mul_le_of_le_one_left (Profile.value_nonneg (σ := σ) (h := σ.offer h :: h)
        (i := proposer h) hδ) (hδ' (proposer h)).le
      have h₃ := mul_le_of_le_one_left
        (le_csInf (a := 0) (hne !proposer h) (by
          rintro _ ⟨h, -, rfl⟩
          exact Profile.value_nonneg hδ)) (hδ' !proposer h).le
      linarith
  have hd := denom_pos hδ hδ' (proposer h)
  have h₁ := hhigh (proposer h)
  have h₂ := hlow (proposer h)
  have h₃ := mul_le_mul_of_nonneg_left (hhigh !proposer h) (hδ !proposer h)
  have h₄ := mul_le_mul_of_nonneg_left (hlow !proposer h) (hδ !proposer h)
  rw [Bool.not_not] at h₃ h₄
  refine le_antisymm ((hsup rfl).trans ?_) (le_trans ?_ (hinf rfl))
  · rw [proposerShare, le_div_iff₀ hd]
    linarith
  · rw [proposerShare, div_le_iff₀ hd]
    linarith

/-- **Rubinstein's theorem.** Bargaining with alternating offers has exactly one subgame-perfect
equilibrium.

Reference: Binmore, Osborne & Rubinstein, *Noncooperative Models of Bargaining* (Handbook of Game
Theory, Vol. 1, 1992), Result 1, for payoffs that are linear in the share. -/
theorem isSubgamePerfect_iff : σ.IsSubgamePerfect δ ↔ σ = equilibrium δ := by
  refine ⟨fun hσ => ?_, fun h => h ▸ isSubgamePerfect_equilibrium hδ hδ'⟩
  have hval := hσ.value_proposer hδ hδ'
  have hnext (h : List Offer) (x : Offer) : σ.value δ (x :: h) (!proposer h) =
      proposerShare δ !proposer h := hval (x :: h)
  -- The offer is accepted, because waiting costs time.
  have hacc (h : List Offer) : σ.accept h (σ.offer h) := by
    by_contra hacc
    have h₁ := hval h
    rw [Profile.value_eq, Profile.valueAfter, ite_eq_right hacc] at h₁
    have h₂ := Profile.value_add_value_le (σ := σ) (h := σ.offer h :: h) (i := proposer h) hδ hδ'
    rw [hnext] at h₂
    have h₃ := proposerShare_eq hδ hδ' (proposer h)
    have h₄ := mul_le_of_le_one_left (proposerShare_pos hδ hδ' !proposer h).le
      (hδ' !proposer h).le
    have h₅ := proposerShare_pos hδ hδ' (proposer h)
    have h₆ := hδ' (proposer h)
    have h₇ := mul_le_mul_of_nonneg_left
      (show σ.value δ (σ.offer h :: h) (proposer h) ≤ proposerShare δ (proposer h) by linarith)
      (hδ (proposer h))
    linarith [mul_lt_of_lt_one_left h₅ h₆]
  have hoff (h : List Offer) : σ.offer h = (equilibrium δ).offer h := by
    have h₁ := hval h
    rw [Profile.value_eq, Profile.valueAfter, ite_eq_left (hacc h), share, ite_eq_left rfl,
      proposerShare_eq hδ hδ'] at h₁
    exact Subtype.ext ((sub_right_injective h₁).trans (coe_offer_equilibrium hδ hδ' h).symm)
  have hans (h : List Offer) (x : Offer) : σ.accept h x ↔ (equilibrium δ).accept h x := by
    have h₁ := hσ.le_valueAfter h x
    rw [hnext] at h₁
    change _ ↔ δ (!proposer h) * proposerShare δ (!proposer h) ≤ x
    constructor
    · intro ha
      have h₂ := h₁.2
      rwa [Profile.valueAfter, ite_eq_left ha, share, ite_eq_right (by simp)] at h₂
    · intro ha
      rcases ha.eq_or_lt with ha | ha
      · have : x = σ.offer h := Subtype.ext
          (ha.symm.trans (hoff h ▸ (coe_offer_equilibrium hδ hδ' h).symm))
        exact this ▸ hacc h
      · by_contra hn
        have h₂ := h₁.1
        rw [Profile.valueAfter, ite_eq_right hn, hnext] at h₂
        exact h₂.not_gt ha
  cases σ
  simp only [equilibrium, Profile.mk.injEq]
  exact ⟨funext hoff, funext fun h => funext fun x => propext (hans h x)⟩

end Shares

/-- Two equally patient players share the unit in the ratio of one to the discount factor. -/
theorem proposerShare_of_eq {d : ℝ} (hd₀ : 0 ≤ d) (hd : d < 1) (i : Bool) :
    proposerShare (fun _ => d) i = 1 / (1 + d) := by
  have h₁ : 1 - d ≠ 0 := (sub_pos.2 hd).ne'
  have h₂ : 1 + d ≠ 0 := by positivity
  rw [proposerShare, show 1 - d * d = (1 - d) * (1 + d) by ring]
  field_simp

/-- If player `i` has the discount rate `r i` and the time `t` between two offers goes to zero, then
the shares are inversely proportional to the discount rates. It no longer matters who makes the
first offer.

Reference: Binmore, Osborne & Rubinstein, *Noncooperative Models of Bargaining* (Handbook of Game
Theory, Vol. 1, 1992), §2.3. -/
theorem tendsto_proposerShare {r : Bool → ℝ} (hr : ∀ i, 0 < r i) (i : Bool) :
    Tendsto (fun t => proposerShare (fun j => Real.exp (-(r j * t))) i) (𝓝[>] 0)
      (𝓝 (r (!i) / (r i + r !i))) := by
  have key (a : ℝ) : Tendsto (fun t => t⁻¹ * (1 - Real.exp (-(a * t)))) (𝓝[>] 0) (𝓝 a) := by
    have h₁ : HasDerivAt (fun t => 1 - Real.exp (-(a * t))) a 0 := by
      have := (((hasDerivAt_id (0 : ℝ)).const_mul a).neg.exp).const_sub 1
      simpa using this
    have h₂ := h₁.tendsto_slope.mono_left (nhdsWithin_mono 0 (s := Ioi 0) (t := {0}ᶜ)
      fun t ht => ne_of_gt (mem_Ioi.1 ht))
    simpa [slope_fun_def] using h₂
  have h := (key (r !i)).div (key (r i + r !i)) (add_pos (hr i) (hr !i)).ne'
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : t⁻¹ ≠ 0 := inv_ne_zero (ne_of_gt ht)
  rw [Pi.div_apply, mul_div_mul_left _ _ ht', proposerShare, ← Real.exp_add]
  ring_nf

end

end GameTheoryLib.AlternatingOffers
