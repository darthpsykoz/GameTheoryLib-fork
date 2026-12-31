module

public import GameTheoryLib.NormalForm.MixedStrategy
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.Set.Card

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Which channel to use

Several users share some channels. In a time slot, each user chooses one channel. A user is
successful if nobody else chooses the same channel. The payoff is `1` for a success and `0`
otherwise.

- `isNashEquilibrium_pure_iff`: the pure equilibria are the choices in which all users are alone,
  or all channels are used.
- `isNashEquilibrium_iff_free`: the mixed equilibria in terms of the probability that a channel is
  free.
- `isNashEquilibrium_iff_uniform`: if each user uses each channel sometimes, then there is only one
  equilibrium. Each user chooses all channels with the same probability.
- `sum_payoff_le`: with more users than channels, at most all channels but one can be used with
  success. A pure equilibrium reaches this number.

The file `TwoChannels` finds all mixed equilibria for two channels.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), §9.3.
-/

namespace GameTheoryLib.Examples.ChannelChoice

open Finset Function StrategicGame Convexity

public section

variable {N C : Type*} [Fintype N] [DecidableEq N] [DecidableEq C]

/-- The game of one time slot. Each user chooses a channel and is successful if nobody else chooses
it.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), §9.3. -/
@[expose]
def channelGame (N C : Type*) [Fintype N] [DecidableEq N] [DecidableEq C] :
    StrategicGame N ℝ where
  strategy _ := C
  payoff p i := if ∀ j, j ≠ i → p j ≠ p i then 1 else 0

/-- The probability that no user except `i` chooses the channel `c`. -/
@[expose]
def free (μ : N → MixedStrategy C) (i : N) (c : C) : ℝ :=
  ∏ j ∈ univ.erase i, (1 - (μ j).weights c)

/-! ### Pure equilibria -/

/-- **Pure equilibria.** The users are in equilibrium if and only if each user is alone, or each
channel is used. -/
theorem isNashEquilibrium_pure_iff {p : N → C} :
    (channelGame N C).IsNashEquilibrium p ↔ Injective p ∨ Surjective p := by
  constructor
  · intro h
    by_contra! hno
    obtain ⟨hinj, hsurj⟩ := hno
    rw [Injective] at hinj
    push Not at hinj
    obtain ⟨i, j, hij, hne⟩ := hinj
    rw [Surjective] at hsurj
    push Not at hsurj
    obtain ⟨c, hc⟩ := hsurj
    have h₁ : (channelGame N C).payoff (deviate p i c) i = 1 := by
      refine ite_eq_left fun k hk => ?_
      change update p i c k ≠ update p i c i
      rw [update_of_ne hk, update_self]
      exact hc k
    have h₂ : (channelGame N C).payoff p i = 0 :=
      ite_eq_right fun h' => h' j hne.symm hij.symm
    have := h₁.symm.trans_le ((h i c).trans_eq h₂)
    norm_num at this
  · have hle (q : N → C) (i : N) : (channelGame N C).payoff q i ≤ 1 := by
      change (if _ then (1 : ℝ) else 0) ≤ 1
      split_ifs <;> norm_num
    have hnn (q : N → C) (i : N) : 0 ≤ (channelGame N C).payoff q i := by
      change 0 ≤ (if _ then (1 : ℝ) else 0)
      split_ifs <;> norm_num
    rintro (h | h) i c
    · refine (hle _ i).trans_eq (Eq.symm (ite_eq_left fun j hj hp => hj (h hp)))
    · by_cases hc : c = p i
      · rw [hc]
        exact (congrArg (fun q => (channelGame N C).payoff q i) (update_eq_self i p)).le
      · obtain ⟨j, rfl⟩ := h c
        have hji : j ≠ i := fun h => hc (h ▸ rfl)
        refine (ite_eq_right fun h' => ?_ : (channelGame N C).payoff _ i = 0).trans_le (hnn p i)
        refine h' j hji ?_
        change update p i (p j) j = update p i (p j) i
        rw [update_of_ne hji, update_self]

/-- With at least as many channels as users, the number of pure equilibria is the number of ways to
give different channels to the users. -/
theorem ncard_pure [Fintype C] (h : Fintype.card N ≤ Fintype.card C) :
    {p : N → C | (channelGame N C).IsNashEquilibrium p}.ncard =
      (Fintype.card C).descFactorial (Fintype.card N) := by
  have hset : {p : N → C | (channelGame N C).IsNashEquilibrium p} =
      Set.range fun e : N ↪ C => (e : N → C) := by
    ext p
    refine isNashEquilibrium_pure_iff.trans ⟨fun hp => ?_, ?_⟩
    · have : Injective p := hp.elim id fun hs =>
        ((Fintype.bijective_iff_surjective_and_card p).2
          ⟨hs, h.antisymm (Fintype.card_le_of_surjective p hs)⟩).1
      exact ⟨⟨p, this⟩, rfl⟩
    · rintro ⟨e, rfl⟩
      exact .inl e.injective
  rw [hset, ← Set.image_univ, Set.ncard_image_of_injective _ DFunLike.coe_injective,
    Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_embedding_eq]

/-! ### How many users can be successful? -/

/-- With more users than channels, at most all channels but one are used with success. -/
theorem sum_payoff_le [Fintype C] (h : Fintype.card C < Fintype.card N) (p : N → C) :
    ∑ i, (channelGame N C).payoff p i ≤ Fintype.card C - 1 := by
  classical
  have hsum : ∑ i, (channelGame N C).payoff p i = #{i | ∀ j, j ≠ i → p j ≠ p i} := by
    change ∑ i, (if ∀ j, j ≠ i → p j ≠ p i then (1 : ℝ) else 0) = _
    rw [sum_boole]
  -- Two users have the same channel, and no successful user has it.
  obtain ⟨i, j, hij, hp⟩ := Fintype.exists_ne_map_eq_of_card_lt p h
  have hcard : #{i | ∀ j, j ≠ i → p j ≠ p i} ≤ #(univ.erase (p i)) := by
    refine card_le_card_of_injOn p (fun k hk => ?_) fun k hk l _ hkl => ?_
    · have hk : ∀ j, j ≠ k → p j ≠ p k := by simpa using hk
      refine mem_coe.2 (mem_erase.2 ⟨fun h' => ?_, mem_univ _⟩)
      by_cases hik : i = k
      · exact hk j (hik ▸ hij.symm) (hp.symm.trans h'.symm)
      · exact hk i hik h'.symm
    · have hk : ∀ j, j ≠ k → p j ≠ p k := by simpa using hk
      by_contra hne
      exact hk l (Ne.symm hne) hkl.symm
  rw [card_erase_of_mem (mem_univ _), card_univ] at hcard
  have hpos : 1 ≤ Fintype.card C := Fintype.card_pos_iff.2 ⟨p i⟩
  rw [hsum, ← Nat.cast_one, ← Nat.cast_sub hpos]
  exact_mod_cast hcard

/-- With more users than channels, some pure equilibrium uses all channels but one with success. -/
theorem exists_sum_payoff_eq [Fintype C] [Nonempty C] (h : Fintype.card C < Fintype.card N) :
    ∃ p : N → C, (channelGame N C).IsNashEquilibrium p ∧
      ∑ i, (channelGame N C).payoff p i = Fintype.card C - 1 := by
  classical
  obtain ⟨e⟩ : Nonempty (C ↪ N) := Embedding.nonempty_of_card_le h.le
  let c₀ : C := Classical.arbitrary C
  let p : N → C := extend e id fun _ => c₀
  have hpe (c : C) : p (e c) = c := e.injective.extend_apply _ _ c
  refine ⟨p, isNashEquilibrium_pure_iff.2 (.inr fun c => ⟨e c, hpe c⟩),
    (sum_payoff_le h p).antisymm ?_⟩
  change _ ≤ ∑ i, (if ∀ j, j ≠ i → p j ≠ p i then (1 : ℝ) else 0)
  have hcard : #(univ.erase c₀) ≤ #{i | ∀ j, j ≠ i → p j ≠ p i} := by
    refine card_le_card_of_injOn e (fun c hc => ?_) e.injective.injOn
    have hc : c ≠ c₀ := by simpa using hc
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
    intro j hj hp
    rw [hpe] at hp
    by_cases hex : ∃ d, e d = j
    · obtain ⟨d, rfl⟩ := hex
      rw [hpe] at hp
      exact hj (hp ▸ rfl)
    · exact hc (hp.symm.trans (extend_apply' _ _ _ hex))
  rw [card_erase_of_mem (mem_univ _), card_univ] at hcard
  rw [sum_boole, ← Nat.cast_one, ← Nat.cast_sub Fintype.card_pos]
  exact_mod_cast hcard

/-! ### Mixed equilibria -/

section Mixed

variable {μ : N → MixedStrategy C}

omit [DecidableEq C] in
/-- The probabilities of a user have the sum one. -/
theorem sum_weights [Fintype C] (p : MixedStrategy C) : ∑ c, p.weights c = 1 := by
  rw [← p.total, Finsupp.sum_fintype _ _ fun _ => rfl]

omit [DecidableEq C] in
/-- A probability is at most one. -/
theorem weights_le_one [Finite C] (p : MixedStrategy C) (c : C) : p.weights c ≤ 1 :=
  have := Fintype.ofFinite C
  (single_le_sum (fun d _ => p.nonneg d) (mem_univ c)).trans_eq (sum_weights p)

omit [DecidableEq C] in
/-- The probability that a channel is free is not negative. -/
theorem free_nonneg [Finite C] (i : N) (c : C) : 0 ≤ free μ i c :=
  prod_nonneg fun j _ => sub_nonneg.2 (weights_le_one (μ j) c)

/-- A user who chooses the channel `c` is successful if it is free. -/
theorem expectedPayoff_deviate_single [Finite C] (μ : N → MixedStrategy C) (i : N) (c : C) :
    (channelGame N C).expectedPayoff (update μ i (.single c)) i = free μ i c := by
  have := Fintype.ofFinite C
  let g (j : N) (d : C) : ℝ := if j = i then 1 else if d = c then 0 else 1
  let _ : ∀ j, Fintype ((channelGame N C).strategy j) := fun _ => inferInstanceAs (Fintype C)
  refine ((channelGame N C).expectedPayoff_eq_sum _ i).trans ?_
  change ∑ p : N → C, (∏ j, (update μ i (.single c) j).weights (p j)) *
    (if ∀ j, j ≠ i → p j ≠ p i then (1 : ℝ) else 0) = _
  have h (p : N → C) : (∏ j, (update μ i (.single c) j).weights (p j)) *
      (if ∀ j, j ≠ i → p j ≠ p i then (1 : ℝ) else 0) =
        ∏ j, (update μ i (.single c) j).weights (p j) * g j (p j) := by
    rw [prod_mul_distrib]
    by_cases hi : p i = c
    · congr 1
      rw [hi]
      split_ifs with hall
      · refine (prod_eq_one fun j _ => ?_).symm
        by_cases hj : j = i
        · exact ite_eq_left hj
        · exact (ite_eq_right hj).trans (ite_eq_right (hall j hj))
      · push Not at hall
        obtain ⟨j, hj, hpj⟩ := hall
        have hz : g j (p j) = 0 := (ite_eq_right hj).trans (ite_eq_left hpj)
        exact (prod_eq_zero (mem_univ j) hz).symm
    · have : ∏ j, (update μ i (.single c) j).weights (p j) = 0 := by
        refine prod_eq_zero (mem_univ i) ?_
        rw [update_self, StdSimplex.weights_single, Finsupp.single_eq_of_ne hi]
      rw [this, zero_mul, zero_mul]
  have hsum (F : N → C → ℝ) : ∑ p : N → C, ∏ j, F j (p j) = ∏ j, ∑ d, F j d := by
    rw [prod_univ_sum, Fintype.piFinset_univ]
  refine (Fintype.sum_congr _ _ h).trans ((hsum fun j d =>
    (update μ i (.single c) j).weights d * g j d).trans ?_)
  rw [← mul_prod_erase _ _ (mem_univ i), free]
  have h₁ : ∑ d, (update μ i (.single c) i).weights d * g i d = 1 := by
    simp only [g, ite_true, mul_one]
    exact sum_weights _
  rw [h₁, one_mul]
  refine prod_congr rfl fun j hj => ?_
  have hj := ne_of_mem_erase hj
  simp only [g, update_of_ne hj, ite_eq_right hj, mul_ite, mul_zero, mul_one]
  rw [← sum_weights (μ j), ← sum_erase_eq_sub (mem_univ c), sum_ite, sum_const_zero, zero_add]
  exact sum_congr (by ext; simp) fun _ _ => rfl

/-- The expected payoff is the probability of a success.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), equation
(9.35). -/
theorem expectedPayoff_eq [Fintype C] (μ : N → MixedStrategy C) (i : N) :
    (channelGame N C).expectedPayoff μ i = ∑ c, (μ i).weights c * free μ i c := by
  have h := (channelGame N C).expectedPayoff_update μ i (μ i)
  refine (congrArg (fun ν => (channelGame N C).expectedPayoff ν i)
    (update_eq_self i μ)).symm.trans (h.trans ?_)
  refine (congrArg (fun f => (μ i).iConvexComb f)
    (funext fun c => expectedPayoff_deviate_single μ i c)).trans ?_
  rw [iConvexComb_eq_sum, Finsupp.sum_fintype _ _ fun _ => by simp]
  exact sum_congr rfl fun c _ => smul_eq_mul _ _

/-- **Mixed equilibria.** A user only chooses channels that are free with the largest
probability. -/
theorem isNashEquilibrium_iff_free [Finite C] :
    (channelGame N C).mixedExtension.IsNashEquilibrium μ ↔
      ∀ i c, 0 < (μ i).weights c → ∀ d, free μ i d ≤ free μ i c := by
  refine ((channelGame N C).isNashEquilibrium_mixedExtension_iff μ).trans ?_
  refine forall₂_congr fun i c => ?_
  have hc : (μ i).weights c ≠ 0 ↔ 0 < (μ i).weights c :=
    ⟨fun h => ((μ i).nonneg c).lt_of_ne' h, ne_of_gt⟩
  refine imp_congr (Finsupp.mem_support_iff.trans hc) (forall_congr' fun d => ?_)
  exact iff_of_eq (congrArg₂ (· ≤ ·) (expectedPayoff_deviate_single μ i d)
    (expectedPayoff_deviate_single μ i c))

omit [DecidableEq C] in
/-- The probability that nobody chooses the channel `c`. -/
private theorem free_mul (i : N) (c : C) :
    free μ i c * (1 - (μ i).weights c) = ∏ j, (1 - (μ j).weights c) :=
  prod_erase_mul _ _ (mem_univ i)

/-- **All users choose all channels.** Let there be at least two users, and let each user choose
each channel sometimes. This is an equilibrium if and only if each user chooses all channels with
the same probability.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), §9.3.2.1,
for three users and two channels. -/
theorem isNashEquilibrium_iff_uniform [Fintype C] [Nontrivial N]
    (hpos : ∀ i c, 0 < (μ i).weights c) :
    (channelGame N C).mixedExtension.IsNashEquilibrium μ ↔
      ∀ i c, (μ i).weights c = 1 / Fintype.card C := by
  rw [isNashEquilibrium_iff_free]
  constructor
  · intro h i c
    have heq (i : N) (c d : C) : free μ i c = free μ i d :=
      (h i d (hpos i d) c).antisymm (h i c (hpos i c) d)
    have hcard : (0 : ℝ) < Fintype.card C := Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨c⟩)
    rcases subsingleton_or_nontrivial C with hC | hC
    · have h₁ := sum_weights (μ i)
      rw [Fintype.sum_subsingleton _ c] at h₁
      rw [h₁, Fintype.card_eq_one_iff.2 ⟨c, fun d => Subsingleton.elim d c⟩]
      norm_num
    have hlt (j : N) (d : C) : 0 < 1 - (μ j).weights d := by
      obtain ⟨e, he⟩ := exists_ne d
      have h₁ := sum_weights (μ j)
      rw [← add_sum_erase _ _ (mem_univ d)] at h₁
      have h₂ := single_le_sum (fun k _ => (μ j).nonneg k) (mem_erase.2 ⟨he, mem_univ e⟩)
      linarith [hpos j e]
    have hsum (j : N) : ∑ d, (1 - (μ j).weights d) = Fintype.card C - 1 := by
      rw [sum_sub_distrib, sum_weights, sum_const, card_univ, nsmul_eq_mul, mul_one]
    have hcard' : (0 : ℝ) < Fintype.card C - 1 := by
      rw [← hsum i]
      exact sum_pos (fun d _ => hlt i d) ⟨c, mem_univ c⟩
    -- For each user, the channels are free with the same probability, and it is the same for all.
    have hfree (j : N) (d : C) :
        free μ j d * (Fintype.card C - 1) = ∑ e, ∏ k, (1 - (μ k).weights e) := by
      rw [← hsum j, mul_sum]
      exact sum_congr rfl fun e _ => by rw [heq j d e, free_mul]
    have hfree' (j k : N) (d e : C) : free μ j d = free μ k e :=
      mul_right_cancel₀ hcard'.ne' ((hfree j d).trans (hfree k e).symm)
    have hfpos (j : N) (d : C) : 0 < free μ j d := prod_pos fun k _ => hlt k d
    -- So all users have the same probabilities.
    have hsame (j k : N) (d : C) : (μ j).weights d = (μ k).weights d := by
      have h₁ := (free_mul (μ := μ) j d).trans (free_mul k d).symm
      rw [hfree' j k d d] at h₁
      linarith [mul_left_cancel₀ (hfpos k d).ne' h₁]
    have hpow (d : C) : free μ i d = (1 - (μ i).weights d) ^ #(univ.erase i) :=
      prod_eq_pow_card fun k _ => by rw [hsame k i d]
    have hne : #(univ.erase i) ≠ 0 := by
      obtain ⟨j, hj⟩ := exists_ne i
      exact (card_pos.2 ⟨j, mem_erase.2 ⟨hj, mem_univ j⟩⟩).ne'
    have hconst (d : C) : (μ i).weights d = (μ i).weights c := by
      have h₁ := (hpow d).symm.trans ((heq i d c).trans (hpow c))
      linarith [(pow_left_inj₀ (hlt i d).le (hlt i c).le hne).1 h₁]
    have h₁ := sum_weights (μ i)
    rw [Fintype.sum_congr _ _ hconst, sum_const, card_univ, nsmul_eq_mul] at h₁
    rw [eq_div_iff hcard.ne', mul_comm, h₁]
  · intro h i c _ d
    refine (prod_congr rfl fun j _ => ?_).le
    rw [h, h]

/-- If all users choose all channels with the same probability, then a user is successful if all
others choose other channels. -/
theorem expectedPayoff_uniform [Fintype C] [Nonempty C]
    (h : ∀ i c, (μ i).weights c = 1 / Fintype.card C) (i : N) :
    (channelGame N C).expectedPayoff μ i =
      (1 - 1 / Fintype.card C) ^ (Fintype.card N - 1) := by
  have hfree (c : C) : free μ i c = (1 - 1 / Fintype.card C) ^ (Fintype.card N - 1) := by
    refine (prod_eq_pow_card fun k _ => by rw [h]).trans ?_
    rw [card_erase_of_mem (mem_univ i), card_univ]
  rw [expectedPayoff_eq, Fintype.sum_congr _ _ fun c => by rw [hfree c], ← sum_mul, sum_weights,
    one_mul]

end Mixed

end

end GameTheoryLib.Examples.ChannelChoice
