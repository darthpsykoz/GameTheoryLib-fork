module

public import GameTheoryLib.Coalitional.WeightedMajority
public import Mathlib.Algebra.Order.Floor.Div
public import Mathlib.Data.ENat.Lattice

import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Logic.Relation
import Mathlib.Order.Preorder.Finite
import Mathlib.Tactic.Linarith

/-!
# Votes over several options

The members of a group vote over several options. One option defeats another one if all members of a
winning coalition like it better. If there are many options, then each of them can be defeated by
another one, and the group cannot settle on any.

Nakamura's theorem says how many options are safe. The Nakamura number of a voting game is the
smallest number of winning coalitions that have no common member. If there are fewer options than
this number, then some option is never defeated, no matter what the members like. If there are at
least as many options, then for some preferences every option is defeated.

If some player has a veto, then there is no limit. If `n` members vote and `q` votes are needed,
then `m` options are safe if and only if `m * (n - q) < n`.
-/

namespace GameTheoryLib.CoalitionalGame

public section

variable {N K A U : Type*}

section Defs

variable [Zero K] [One K]

/-- Option `a` defeats option `b` if all members of a winning coalition like `a` better. Player `i`
values the option `a` at `u i a`.

Reference: Moulin, *Social Choice*, in *Handbook of Game Theory* 2 (1994), §1.4. -/
@[expose]
def Defeats [LT U] (G : CoalitionalGame N K) (u : N → A → U) (a b : A) : Prop :=
  ∃ S, G.worth S = 1 ∧ ∀ i ∈ S, u i b < u i a

/-- The smallest number of winning coalitions without a common member. It is infinite if there are
no such coalitions.

Reference: Moulin, *Social Choice*, in *Handbook of Game Theory* 2 (1994), §1.4. -/
noncomputable def nakamuraNumber (G : CoalitionalGame N K) : ℕ∞ :=
  ⨅ (𝒯 : Finset (Finset N)) (_ : (∀ T ∈ 𝒯, G.worth T = 1) ∧ ∀ i, ∃ T ∈ 𝒯, i ∉ T), (𝒯.card : ℕ∞)

variable {G : CoalitionalGame N K}

/-- Winning coalitions without a common member give an upper bound. -/
theorem nakamuraNumber_le {𝒯 : Finset (Finset N)} (h : ∀ T ∈ 𝒯, G.worth T = 1)
    (h' : ∀ i, ∃ T ∈ 𝒯, i ∉ T) : G.nakamuraNumber ≤ 𝒯.card :=
  iInf₂_le 𝒯 ⟨h, h'⟩

/-- If the Nakamura number is at most `m`, then at most `m` winning coalitions have no common
member. -/
theorem exists_of_nakamuraNumber_le {m : ℕ} (h : G.nakamuraNumber ≤ m) :
    ∃ 𝒯 : Finset (Finset N), 𝒯.card ≤ m ∧ (∀ T ∈ 𝒯, G.worth T = 1) ∧ ∀ i, ∃ T ∈ 𝒯, i ∉ T := by
  by_contra! hno
  have : ((m + 1 : ℕ) : ℕ∞) ≤ G.nakamuraNumber := le_iInf₂ fun 𝒯 h𝒯 => by
    by_contra hlt
    rw [Nat.cast_le, not_le, Nat.lt_succ_iff] at hlt
    obtain ⟨i, hi⟩ := hno 𝒯 hlt h𝒯.1
    obtain ⟨T, hT, hiT⟩ := h𝒯.2 i
    exact hiT (hi T hT)
  have := this.trans h
  rw [Nat.cast_le] at this
  omega

/-- **Few options are safe.** Let there be fewer options than the Nakamura number. Then some option
is not defeated by any other one, no matter what the players like.

Reference: Moulin, *Social Choice*, in *Handbook of Game Theory* 2 (1994), Theorem 2
(Nakamura). -/
theorem exists_forall_not_defeats [Preorder U] {B : Finset A} (hB : B.Nonempty)
    (h : (B.card : ℕ∞) < G.nakamuraNumber) (u : N → A → U) :
    ∃ b ∈ B, ∀ a ∈ B, ¬ G.Defeats u a b := by
  classical
  by_contra! hdef
  choose! f hf T hT hu using hdef
  refine h.not_ge (le_trans (nakamuraNumber_le (𝒯 := B.image T) ?_ fun i => ?_)
    (Nat.cast_le.2 Finset.card_image_le))
  · simpa using hT
  · obtain ⟨b, hb⟩ := B.exists_maximalFor (u i) hB
    refine ⟨T b, Finset.mem_image_of_mem T hb.1, fun hi => ?_⟩
    have := hu b hb.1 i hi
    exact this.not_ge (hb.2 (hf b hb.1) this.le)

/-- With fewer options than the Nakamura number, no chain of defeats leads back to its start. -/
theorem not_transGen_defeats [Preorder U] [Fintype A]
    (h : (Fintype.card A : ℕ∞) < G.nakamuraNumber) (u : N → A → U) (a : A) :
    ¬ Relation.TransGen (G.Defeats u) a a := by
  classical
  intro ha
  obtain ⟨b, hb, hmax⟩ := exists_forall_not_defeats
    (B := {b | Relation.TransGen (G.Defeats u) a b ∧ Relation.TransGen (G.Defeats u) b a})
    ⟨a, by simpa using ha⟩ ((Nat.cast_le.2 (Finset.card_le_univ _)).trans_lt h) u
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb hmax
  obtain ⟨c, hac, hcb⟩ := Relation.TransGen.tail'_iff.1 hb.1
  exact hmax c ⟨Relation.TransGen.trans_left ha hac, .head hcb hb.2⟩ hcb

/-- **Many options are not safe.** Let there be at least as many options as the Nakamura number.
Then there are strict preferences for which every option is defeated.

Reference: Moulin, *Social Choice*, in *Handbook of Game Theory* 2 (1994), Theorem 2
(Nakamura). -/
theorem exists_forall_exists_defeats [Nonempty N] [Fintype A]
    (h : G.nakamuraNumber ≤ Fintype.card A) :
    ∃ u : N → A → ℕ, (∀ i, Function.Injective (u i)) ∧ ∀ b, ∃ a, G.Defeats u a b := by
  obtain ⟨𝒯, hcard, hwin, hno⟩ := exists_of_nakamuraNumber_le h
  obtain ⟨k, hk⟩ : ∃ k, 𝒯.card = k := ⟨_, rfl⟩
  have hk₀ : 0 < k := by
    obtain ⟨T, hT, -⟩ := hno (Classical.arbitrary N)
    exact hk ▸ Finset.card_pos.2 ⟨T, hT⟩
  let t := 𝒯.equivFinOfCardEq hk
  let e := Fintype.equivFin A
  set n := Fintype.card A
  rw [hk] at hcard
  -- The coalition with the number `c i` does not contain player `i`.
  have hc (i : N) : ∃ c : Fin k, i ∉ (t.symm c).1 := by
    obtain ⟨T, hT, hi⟩ := hno i
    exact ⟨t ⟨T, hT⟩, by simpa using hi⟩
  choose c hc using hc
  -- Player `i` likes the option after `c i` least among the first `k`, and then more and more.
  let r (i : N) (x : ℕ) : ℕ := if x ≤ c i then x + k else x
  let u (i : N) (a : A) : ℕ := if (e a : ℕ) < k then n + r i (e a) else e a
  refine ⟨u, fun i a b hab => ?_, fun b => ?_⟩
  · have ha := (e a).isLt
    have hb := (e b).isLt
    have hi := (c i).isLt
    simp only [u, r] at hab
    refine e.injective (Fin.ext ?_)
    split_ifs at hab <;> omega
  · by_cases hb : (e b : ℕ) < k
    · let j : Fin k := ⟨e b, hb⟩
      by_cases hj : (e b : ℕ) + 1 < k
      · refine ⟨e.symm ⟨e b + 1, by omega⟩, (t.symm j).1, hwin _ (t.symm j).2, fun i hi => ?_⟩
        have hne : (c i : ℕ) ≠ e b := fun h => hc i (by
          rwa [show c i = j from Fin.ext h])
        simp only [u, r, Equiv.apply_symm_apply]
        split_ifs <;> omega
      · refine ⟨e.symm ⟨0, by omega⟩, (t.symm j).1, hwin _ (t.symm j).2, fun i hi => ?_⟩
        have hne : (c i : ℕ) ≠ e b := fun h => hc i (by
          rwa [show c i = j from Fin.ext h])
        have := (c i).isLt
        simp only [u, r, Equiv.apply_symm_apply]
        split_ifs <;> omega
    · refine ⟨e.symm ⟨0, by omega⟩, (t.symm ⟨0, hk₀⟩).1, hwin _ (t.symm _).2, fun i _ => ?_⟩
      have := (e b).isLt
      simp only [u, r, Equiv.apply_symm_apply]
      split_ifs <;> omega

/-- **Nakamura's theorem.** For all preferences, some option is not defeated if and only if there
are fewer options than the Nakamura number.

Reference: Moulin, *Social Choice*, in *Handbook of Game Theory* 2 (1994), Theorem 2
(Nakamura). -/
theorem forall_exists_not_defeats_iff [Nonempty N] [Fintype A] [Nonempty A] :
    (∀ u : N → A → ℕ, ∃ b, ∀ a, ¬ G.Defeats u a b) ↔
      (Fintype.card A : ℕ∞) < G.nakamuraNumber := by
  constructor
  · intro h
    by_contra hle
    obtain ⟨u, -, hu⟩ := exists_forall_exists_defeats (not_lt.1 hle)
    obtain ⟨b, hb⟩ := h u
    obtain ⟨a, ha⟩ := hu b
    exact hb a ha
  · intro h u
    obtain ⟨b, -, hb⟩ := exists_forall_not_defeats (B := Finset.univ) Finset.univ_nonempty h u
    exact ⟨b, fun a => hb a (Finset.mem_univ a)⟩

/-- If a player has a veto, then this player belongs to all winning coalitions. -/
theorem HasVeto.nakamuraNumber_eq_top [NeZero (1 : K)] {i : N} (hi : G.HasVeto i) :
    G.nakamuraNumber = ⊤ := by
  refine iInf₂_eq_top.2 fun 𝒯 h𝒯 => ?_
  obtain ⟨T, hT, hiT⟩ := h𝒯.2 i
  exact absurd ((h𝒯.1 T hT).symm.trans (hi T hiT)) one_ne_zero

/-- **A veto makes all votes safe.** The Nakamura number is infinite if and only if some player has
a veto. -/
theorem IsVotingGame.nakamuraNumber_eq_top_iff [NeZero (1 : K)] [Finite N]
    (hG : G.IsVotingGame) : G.nakamuraNumber = ⊤ ↔ ∃ i, G.HasVeto i := by
  classical
  have := Fintype.ofFinite N
  constructor
  · intro h
    by_contra! hv
    refine (ENat.natCast_lt_top _).not_ge (h ▸ nakamuraNumber_le (G := G)
      (𝒯 := {T | G.worth T = 1}) (by simp) fun i => ?_)
    have := hv i
    simp only [HasVeto, not_forall] at this
    obtain ⟨S, hS, h₁⟩ := this
    exact ⟨S, by simpa using (hG.eq_zero_or_eq_one S).resolve_left h₁, hS⟩
  · rintro ⟨i, hi⟩
    exact hi.nakamuraNumber_eq_top

end Defs

/-! ### Votes with a quota -/

section Quota

variable [Fintype N] {q : ℕ} (hq : 0 < q)

include hq in
/-- **The Nakamura number of a vote with a quota.** Let `n` players vote, and let `q < n` votes be
needed. Then the Nakamura number is `n / (n - q)`, rounded up.

Reference: Moulin, *Social Choice*, in *Handbook of Game Theory* 2 (1994), §1.4. -/
theorem nakamuraNumber_majorityGame (hn : q < Fintype.card N) :
    (majorityGame q hq fun _ : N => 1).nakamuraNumber =
      (Fintype.card N ⌈/⌉ (Fintype.card N - q) : ℕ) := by
  classical
  set n := Fintype.card N
  have hd : 0 < n - q := by omega
  have hworth (S : Finset N) : (majorityGame q hq fun _ : N => 1).worth S = 1 ↔ q ≤ S.card := by
    simp [majorityGame]
  apply le_antisymm
  · let e := Fintype.equivFin N
    let T (j : ℕ) : Finset N := {i | (e i : ℕ) / (n - q) ≠ j}
    refine (nakamuraNumber_le (𝒯 := (Finset.range (n ⌈/⌉ (n - q))).image T) ?_ fun i => ?_).trans
      (Nat.cast_le.2 (Finset.card_image_le.trans (Finset.card_range _).le))
    · simp only [Finset.mem_image, forall_exists_index, and_imp]
      rintro _ j - rfl
      rw [hworth]
      have h1 : (T j).card + ({i | (e i : ℕ) / (n - q) = j} : Finset N).card = n := by
        rw [add_comm]
        exact (Finset.card_filter_add_card_filter_not fun i => (e i : ℕ) / (n - q) = j).trans
          Finset.card_univ
      have h2 : ({i | (e i : ℕ) / (n - q) = j} : Finset N).card ≤ n - q := by
        calc _ ≤ (Finset.Ico (j * (n - q)) (j * (n - q) + (n - q))).card := by
              refine Finset.card_le_card_of_injOn (fun i => (e i : ℕ)) (fun i hi => ?_)
                fun a _ b _ h => e.injective (Fin.ext h)
              simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hi
              rw [Nat.div_eq_iff hd] at hi
              simp only [Finset.coe_Ico, Set.mem_Ico]
              omega
          _ = n - q := by simp
      omega
    · refine ⟨T (e i / (n - q)), Finset.mem_image_of_mem T ?_, by simp [T]⟩
      rw [Finset.mem_range]
      by_contra! hle
      rw [ceilDiv_le_iff_le_mul hd] at hle
      have h1 := Nat.div_mul_le_self (e i : ℕ) (n - q)
      have h2 := (e i).isLt
      rw [mul_comm] at h1
      omega
  · refine le_iInf₂ fun 𝒯 h𝒯 => ?_
    rw [Nat.cast_le, ceilDiv_le_iff_le_mul hd]
    calc n = (Finset.univ : Finset N).card := rfl
      _ ≤ (𝒯.biUnion fun T => Tᶜ).card := Finset.card_le_card fun i _ => by
          obtain ⟨T, hT, hi⟩ := h𝒯.2 i
          exact Finset.mem_biUnion.2 ⟨T, hT, Finset.mem_compl.2 hi⟩
      _ ≤ 𝒯.card * (n - q) := Finset.card_biUnion_le_card_mul _ _ _ fun T hT => by
          have := (hworth T).1 (h𝒯.1 T hT)
          rw [Finset.card_compl]
          omega
      _ = (n - q) * 𝒯.card := mul_comm _ _

/-- **How many options are safe?** Let `n` players vote, and let `q ≤ n` votes be needed. Some of
`m` options is never defeated, for all preferences, if and only if `m * (n - q) < n`.

Reference: Moulin, *Social Choice*, in *Handbook of Game Theory* 2 (1994), §1.4. -/
theorem forall_exists_not_defeats_majorityGame_iff (hn : q ≤ Fintype.card N) [Fintype A]
    [Nonempty A] :
    (∀ u : N → A → ℕ, ∃ b, ∀ a, ¬ (majorityGame q hq fun _ : N => 1).Defeats u a b) ↔
      Fintype.card A * (Fintype.card N - q) < Fintype.card N := by
  have : Nonempty N := Fintype.card_pos_iff.1 (by omega)
  rw [forall_exists_not_defeats_iff]
  rcases hn.eq_or_lt with rfl | hn
  · have hv :
        (majorityGame (Fintype.card N) hq fun _ : N => 1).HasVeto (Classical.arbitrary N) := by
      intro S hS
      have := Finset.card_lt_univ_of_notMem hS
      simpa [majorityGame] using this
    rw [hv.nakamuraNumber_eq_top]
    simpa using hq
  · rw [nakamuraNumber_majorityGame hq hn, Nat.cast_lt, ← not_le,
      ceilDiv_le_iff_le_mul (by omega), not_le, mul_comm]

end Quota

end

end GameTheoryLib.CoalitionalGame
