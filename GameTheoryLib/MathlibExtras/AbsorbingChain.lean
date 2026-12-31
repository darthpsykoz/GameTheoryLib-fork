module

public import GameTheoryLib.MathlibExtras.DiscountedChain
public import Mathlib.Logic.Relation

import GameTheoryLib.MathlibExtras.StationaryLaw
import Mathlib.Tactic.Linarith

/-!
# Random walks along a relation

In each step, a random walk follows an arrow of a relation, or it stays where it is. Every arrow has
a positive probability. A sink is a state without outgoing arrows. On a finite set, the walk ends in
a sink with probability one from every start if and only if there is a path from every state to a
sink.
-/

namespace GameTheoryLib.MathlibExtras

public section

open Convexity Filter MeasureTheory
open scoped Topology

variable {S : Type*} {R : S → S → Prop} {P : S → StdSimplex ℝ S}

/-- The transition law `P` follows the arrows of `R`: every arrow has a positive probability, and
apart from staying, nothing else happens. -/
structure IsRandomWalkAlong (R : S → S → Prop) (P : S → StdSimplex ℝ S) : Prop where
  pos {s t : S} : R s t → 0 < (P s).weights t
  eq_or_rel {s t : S} : 0 < (P s).weights t → t = s ∨ R s t

/-- On a finite set, there is a random walk along every relation. -/
theorem exists_isRandomWalkAlong [Finite S] (R : S → S → Prop) :
    ∃ P : S → StdSimplex ℝ S, IsRandomWalkAlong R P := by
  classical
  let := Fintype.ofFinite S
  have hle (s : S) : ∑ t, (if R s t then (1 / Fintype.card S : ℝ) else 0) ≤ 1 := by
    have : Nonempty S := ⟨s⟩
    calc ∑ t, (if R s t then (1 / Fintype.card S : ℝ) else 0)
        ≤ ∑ _t : S, (1 / Fintype.card S : ℝ) := Finset.sum_le_sum fun t _ => by
          split
          exacts [le_rfl, by positivity]
      _ = 1 := by simp
  have h (s : S) := exists_weights_eq_add_ite
    (r := fun t => if R s t then (1 / Fintype.card S : ℝ) else 0)
    (fun t => by split <;> positivity) (hle s) s
  choose P hP using h
  refine ⟨P, fun {s t} hst => ?_, fun {s t} hst => ?_⟩
  · have : Nonempty S := ⟨s⟩
    have hcard : (0 : ℝ) < 1 / Fintype.card S := by
      have := Fintype.card_pos (α := S)
      positivity
    rw [hP, ite_eq_left hst]
    refine add_pos_of_pos_of_nonneg hcard ?_
    split
    exacts [sub_nonneg.2 (hle s), le_rfl]
  · by_contra! h
    rw [hP, ite_eq_right h.2, ite_eq_right h.1, add_zero] at hst
    exact lt_irrefl _ hst

variable [MeasurableSpace S] [MeasurableSingletonClass S] [Finite S]

/-- With probability one, a Markov chain only makes steps that have a positive probability. -/
theorem ae_forall_weights_pos (P : S → StdSimplex ℝ S) (s : S) :
    ∀ᵐ x ∂chainLaw P s, ∀ n,
      0 < (P (chainState s n x)).weights (chainState s (n + 1) x) := by
  classical
  refine ae_all_iff.2 fun n => ?_
  let last (h : Fin n → S) : S := Fin.cons (α := fun _ => S) s h (Fin.last n)
  have hlast (x : ℕ → S) : last (Trajectory.past n x) = chainState s n x := by
    cases n <;> rfl
  let f (h : Fin n → S) (y : S) : ℝ := if 0 < (P (last h)).weights y then 0 else 1
  have hf : ∫ x, f (Trajectory.past n x) (x n) ∂chainLaw P s = 0 := by
    refine (Trajectory.integral_step _ n f).trans ?_
    refine (integral_congr_ae (Eventually.of_forall fun x => ?_)).trans (integral_zero _ _)
    let := Fintype.ofFinite S
    change (P (last _)).iConvexComb (f _) = 0
    rw [iConvexComb_eq_univ_sum]
    refine Finset.sum_eq_zero fun y _ => ?_
    simp only [f]
    split
    case isTrue => exact mul_zero _
    case isFalse h =>
      rw [le_antisymm (not_lt.1 h) (StdSimplex.weights_nonneg _), zero_mul]
  have hint : Integrable (fun x => f (Trajectory.past n x) (x n)) (chainLaw P s) := by
    have := Trajectory.integrable_past (μ := chainLaw P s) (n + 1)
      fun h : Fin (n + 1) → S => f (Fin.init h) (h (Fin.last n))
    exact this
  have h0 (x : ℕ → S) : 0 ≤ f (Trajectory.past n x) (x n) := by
    simp only [f]
    split <;> norm_num
  filter_upwards [(integral_eq_zero_iff_of_nonneg h0 hint).1 hf] with x hx
  by_contra h
  simp only [f, hlast, Pi.zero_apply] at hx
  exact one_ne_zero ((ite_eq_right h).symm.trans hx)

omit [MeasurableSpace S] [MeasurableSingletonClass S] in
/-- If a sink can be reached from every state, then the probability to be outside of the sinks tends
to zero. -/
private theorem tendsto_iterate_zero (hP : IsRandomWalkAlong R P)
    (h : ∀ s, ∃ t, (∀ u, ¬ R t u) ∧ Relation.ReflTransGen R s t) (f : S → ℝ)
    (hf : ∀ s, f s = open Classical in if ∀ u, ¬ R s u then 0 else 1) (s : S) :
    Tendsto (fun n => (nextMean P)^[n] f s) atTop (𝓝 0) := by
  classical
  let := Fintype.ofFinite S
  have hmono {g g' : S → ℝ} (hg : g ≤ g') : nextMean P g ≤ nextMean P g' := fun s =>
    iConvexComb_mono fun t _ => hg t
  have hf0 (s : S) : 0 ≤ f s := by
    rw [hf]
    split <;> norm_num
  have hf1 (s : S) : f s ≤ 1 := by
    rw [hf]
    split <;> norm_num
  have hsink {s : S} (hs : ∀ u, ¬ R s u) (g : S → ℝ) : nextMean P g s = g s := by
    have h0 (t : S) (ht : t ≠ s) : (P s).weights t = 0 := by
      refine le_antisymm (not_lt.1 fun hpos => ?_) (StdSimplex.weights_nonneg _)
      exact (hP.eq_or_rel hpos).elim ht (hs t)
    have hsum : ∑ t, (P s).weights t = 1 := by
      rw [← (P s).total, Finsupp.sum_fintype _ _ fun _ => rfl]
    rw [Finset.sum_eq_single s (fun t _ => h0 t) (by simp)] at hsum
    change (P s).iConvexComb g = _
    rw [iConvexComb_eq_univ_sum, Finset.sum_eq_single s (fun t _ ht => by rw [h0 t ht, zero_mul])
      (by simp), hsum, one_mul]
  -- The probability to be outside decreases, so it has a limit.
  have hstep : nextMean P f ≤ f := by
    intro s
    by_cases hs : ∀ u, ¬ R s u
    · exact (hsink hs f).le
    · rw [hf s, ite_eq_right hs]
      refine (hmono (g' := fun _ => 1) hf1 s).trans_eq ?_
      exact iConvexComb_const _ _
  have hanti (s : S) : Antitone fun n => (nextMean P)^[n] f s := by
    refine antitone_nat_of_succ_le fun n => ?_
    induction n generalizing s with
    | zero => exact hstep s
    | succ n ih =>
      have h := hmono (g := (nextMean P)^[n + 1] f) ih s
      rwa [← Function.iterate_succ_apply' (nextMean P) (n + 1),
        ← Function.iterate_succ_apply' (nextMean P) n] at h
  have hnonneg (n : ℕ) (s : S) : 0 ≤ (nextMean P)^[n] f s := by
    induction n generalizing s with
    | zero => exact hf0 s
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      refine le_of_eq_of_le ?_ (hmono (g := fun _ => 0) ih s)
      exact (iConvexComb_const _ _).symm
  have hlim (s : S) : ∃ l, Tendsto (fun n => (nextMean P)^[n] f s) atTop (𝓝 l) :=
    ⟨_, tendsto_atTop_ciInf (hanti s) ⟨0, by rintro _ ⟨n, rfl⟩; exact hnonneg n s⟩⟩
  choose l hl using hlim
  have hl0 (s : S) : 0 ≤ l s := ge_of_tendsto' (hl s) fun n => hnonneg n s
  have hharm (s : S) : ∑ t, (P s).weights t * l t = l s := by
    refine tendsto_nhds_unique ?_ ((tendsto_add_atTop_iff_nat 1).2 (hl s))
    have : Tendsto (fun n => ∑ t, (P s).weights t * (nextMean P)^[n] f t) atTop
        (𝓝 (∑ t, (P s).weights t * l t)) :=
      tendsto_finsetSum _ fun t _ => (hl t).const_mul _
    refine this.congr fun n => ?_
    rw [Function.iterate_succ_apply']
    exact (iConvexComb_eq_univ_sum _ _).symm
  -- The limit is constant along the arrows from a state where it is largest.
  have : Nonempty S := ⟨s⟩
  obtain ⟨m, hm⟩ := Finite.exists_max l
  have hpath {t : S} (ht : Relation.ReflTransGen R m t) : l t = l m := by
    induction ht with
    | refl => rfl
    | @tail u t _ hut ih =>
      by_contra hne
      have hlt : l t < l m := lt_of_le_of_ne (hm t) hne
      have hsum : ∑ v, (P u).weights v = 1 := by
        rw [← (P u).total, Finsupp.sum_fintype _ _ fun _ => rfl]
      have : ∑ v, (P u).weights v * l v < ∑ v, (P u).weights v * l m :=
        Finset.sum_lt_sum
          (fun v _ => mul_le_mul_of_nonneg_left (hm v) (StdSimplex.weights_nonneg _))
          ⟨t, Finset.mem_univ t, mul_lt_mul_of_pos_left hlt (hP.pos hut)⟩
      rw [hharm, ← Finset.sum_mul, hsum, one_mul, ih] at this
      exact lt_irrefl _ this
  obtain ⟨t, ht, hmt⟩ := h m
  have hlt : l t = 0 := by
    refine tendsto_nhds_unique (hl t) (tendsto_const_nhds.congr fun n => ?_)
    induction n with
    | zero => exact ((hf t).trans (ite_eq_left ht)).symm
    | succ n ih => rw [Function.iterate_succ_apply', hsink ht, ← ih]
  have hs0 : l s = 0 := le_antisymm ((hm s).trans_eq ((hpath hmt).symm.trans hlt)) (hl0 s)
  exact hs0 ▸ hl s

/-- **A random walk ends in a sink with probability one, from every start, if and only if there is a
path from every state to a sink.** -/
theorem forall_ae_eventually_sink_iff (hP : IsRandomWalkAlong R P) :
    (∀ s, ∀ᵐ x ∂chainLaw P s, ∃ t, (∀ u, ¬ R t u) ∧ ∀ᶠ n in atTop, chainState s n x = t) ↔
      ∀ s, ∃ t, (∀ u, ¬ R t u) ∧ Relation.ReflTransGen R s t := by
  classical
  constructor
  · intro h s
    obtain ⟨x, ⟨t, ht, hx⟩, hpos⟩ := ((h s).and (ae_forall_weights_pos P s)).exists
    obtain ⟨n, hn⟩ := hx.exists
    refine ⟨t, ht, hn ▸ ?_⟩
    clear hn
    induction n with
    | zero => exact .refl
    | succ n ih =>
      rcases hP.eq_or_rel (hpos n) with h' | h'
      · exact h' ▸ ih
      · exact ih.tail h'
  · intro h s
    let f (s : S) : ℝ := if ∀ u, ¬ R s u then 0 else 1
    have hf0 (s : S) : 0 ≤ f s := by
      simp only [f]
      split <;> norm_num
    have hlim := tendsto_iterate_zero hP h f (fun _ => by simp only [f]) s
    -- The event to be outside of the sinks at all times has probability zero.
    have hnever : ∀ᵐ x ∂chainLaw P s, ∃ n, ∀ u, ¬ R (chainState s n x) u := by
      have hmeas (n : ℕ) : Measurable (chainState s n) := by
        cases n
        exacts [measurable_const, measurable_pi_apply _]
      have hint (n : ℕ) : (chainLaw P s).real {x | ¬ ∀ u, ¬ R (chainState s n x) u} =
          (nextMean P)^[n] f s := by
        have hset : MeasurableSet {x | ¬ ∀ u, ¬ R (chainState s n x) u} :=
          hmeas n (Set.toFinite {t | ¬ ∀ u, ¬ R t u}).measurableSet
        rw [← integral_chainState, ← integral_indicator_one hset]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        by_cases hx : ∀ u, ¬ R (chainState s n x) u <;> simp [f, Set.indicator, hx]
      rw [ae_iff, ← measureReal_eq_zero_iff]
      refine le_antisymm (ge_of_tendsto' hlim fun n => ?_) measureReal_nonneg
      rw [← hint]
      exact measureReal_mono fun x hx => not_exists.1 hx n
    filter_upwards [hnever, ae_forall_weights_pos P s] with x ⟨n, hn⟩ hpos
    refine ⟨_, hn, eventually_atTop.2 ⟨n, fun m hm => ?_⟩⟩
    induction m, hm using Nat.le_induction with
    | base => rfl
    | succ m _ ih =>
      have hm := hpos m
      rw [ih] at hm
      exact (hP.eq_or_rel hm).resolve_right (hn _)

end

end GameTheoryLib.MathlibExtras
