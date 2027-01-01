module

public import GameTheoryLib.Repeated.Discounted.Renegotiation

import GameTheoryLib.MathlibExtras.ConcaveEnvelope
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.Combination
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Module

/-!
# Agreements that no other agreement can replace

In a weakly renegotiation-proof equilibrium, the players never want to go back to another part of
the same plan. But they could also agree on a new plan. A strongly renegotiation-proof equilibrium
also survives this: after no history, another weakly renegotiation-proof equilibrium is better for
all players.

* This is true if all continuation payoffs are efficient
  (`IsWeaklyRenegotiationProof.isStronglyRenegotiationProof`).
* For two players, an efficient profile can be played forever if each player has a worst efficient
  agreement, and a punishment before this agreement starts
  (`eventually_isStronglyRenegotiationProof`).

Efficient means that a payoff vector is maximal among the feasible payoffs: no player can get more
without a loss for another player.
-/

namespace GameTheoryLib

public section

open Filter MathlibExtras StrategicGame
open scoped Topology

variable {N : Type*}

/-- Let all players count in a weighted sum of the payoffs. If a feasible vector has the largest
weighted sum, then it is efficient. -/
theorem StrategicGame.maximal_of_weights [Fintype N] {S : StrategicGame N ℝ} {l v : N → ℝ}
    (hl : ∀ i, 0 < l i) (hv : v ∈ S.feasiblePayoffs)
    (h : ∀ a, ∑ i, l i * S.payoff a i ≤ ∑ i, l i * v i) :
    Maximal (· ∈ S.feasiblePayoffs) v := by
  have hle : S.feasiblePayoffs ⊆ {w | ∑ i, l i * w i ≤ ∑ i, l i * v i} := by
    refine convexHull_min (Set.range_subset_iff.2 h) fun x hx y hy a b ha hb hab => ?_
    have hx : ∑ i, l i * x i ≤ ∑ i, l i * v i := hx
    have hy : ∑ i, l i * y i ≤ ∑ i, l i * v i := hy
    have he : ∑ i, l i * (a • x + b • y) i = a * ∑ i, l i * x i + b * ∑ i, l i * y i := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    change ∑ i, l i * (a • x + b • y) i ≤ _
    rw [he, ← one_mul (∑ i, l i * v i), ← hab, add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
  refine ⟨hv, fun w hw hvw i => ?_⟩
  by_contra hlt
  have hw : ∑ i, l i * w i ≤ ∑ i, l i * v i := hle hw
  exact (Finset.sum_lt_sum (fun k _ => mul_le_mul_of_nonneg_left (hvw k) (hl k).le)
    ⟨i, Finset.mem_univ i, mul_lt_mul_of_pos_left (not_le.1 hlt) (hl i)⟩).not_ge hw

namespace RepeatedGame

variable {G : RepeatedGame N}

/-- A closed convex set that contains the payoffs of all rounds also contains the payoffs of the
repeated game. -/
theorem pathPayoff_mem (hb : ∀ i, G.BoundedPayoff i) {K : Set (N → ℝ)} (hK : IsClosed K)
    (hc : Convex ℝ K) {y : ℕ → G.stage.Profile} (hy : ∀ t, G.stage.payoff (y t) ∈ K) :
    G.pathPayoff G.discount y ∈ K := by
  by_contra hn
  have h₁ := sub_pos.2 G.discount_lt_one
  obtain ⟨f, r, hr, hfv⟩ := geometric_hahn_banach_closed_point hc hK hn
  have hs : HasSum (fun t : ℕ => (G.discount ^ t * (1 - G.discount)) • G.stage.payoff (y t))
      (G.pathPayoff G.discount y) := by
    refine Pi.hasSum.2 fun i => ?_
    obtain ⟨M, hM⟩ := hb i
    have := hasSum_discountedAverage G.discount_nonneg G.discount_lt_one
      (r := fun t => G.stage.payoff (y t) i) fun t => hM (y t)
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
    exact this
  have hg := (hasSum_geometric_of_lt_one G.discount_nonneg G.discount_lt_one).mul_right
    ((1 - G.discount) * r)
  rw [← mul_assoc, inv_mul_cancel₀ h₁.ne', one_mul] at hg
  refine hfv.not_ge (hasSum_le (fun t => ?_) (f.hasSum hs) hg)
  rw [map_smul, smul_eq_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hr _ (hy t)).le h₁.le)
    (pow_nonneg G.discount_nonneg t)

/-- The payoffs of each plan are feasible, if the feasible payoffs are closed. -/
theorem payoffAt_mem_feasiblePayoffs (hb : ∀ i, G.BoundedPayoff i)
    (hcl : IsClosed G.stage.feasiblePayoffs) (σ : G.Profile) :
    G.payoffAt G.discount σ ∈ G.stage.feasiblePayoffs :=
  pathPayoff_mem hb hcl (convex_convexHull ℝ _) fun _ => subset_convexHull ℝ _ ⟨_, rfl⟩

variable [DecidableEq N] {σ : G.Profile}

/-- What follows after a history is subgame perfect again. -/
theorem IsSubgamePerfect.continuation (hσ : G.IsSubgamePerfect σ) {t : ℕ} (h : G.History t) :
    G.IsSubgamePerfect (G.continuation σ h) := by
  induction t with
  | zero => rwa [Subsingleton.elim h Fin.elim0, continuation_empty]
  | succ t ih =>
    rw [← Fin.snoc_init_self h, continuation_snoc]
    exact (ih _).after _

variable (G) in
/-- A weakly renegotiation-proof equilibrium is strongly renegotiation proof if after no history,
another weakly renegotiation-proof equilibrium is better for all players.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), Definition 4.6.3. -/
@[expose]
def IsStronglyRenegotiationProof (σ : G.Profile) : Prop :=
  G.IsWeaklyRenegotiationProof σ ∧ ∀ (t : ℕ) (h : G.History t) (τ : G.Profile),
    G.IsWeaklyRenegotiationProof τ →
      ¬ ∀ i, G.payoffAt G.discount (G.continuation σ h) i < G.payoffAt G.discount τ i

/-- **Efficient plans cannot be replaced.** If all continuation payoffs of a weakly
renegotiation-proof equilibrium are efficient, then it is strongly renegotiation proof. -/
theorem IsWeaklyRenegotiationProof.isStronglyRenegotiationProof [Nonempty N]
    (hb : ∀ i, G.BoundedPayoff i) (hcl : IsClosed G.stage.feasiblePayoffs)
    (hσ : G.IsWeaklyRenegotiationProof σ)
    (h : ∀ {n : ℕ} (k : G.History n), Maximal (· ∈ G.stage.feasiblePayoffs)
      (G.payoffAt G.discount (G.continuation σ k))) :
    G.IsStronglyRenegotiationProof σ :=
  ⟨hσ, fun _ k τ _ H => (H (Classical.arbitrary N)).not_ge
    ((h k).2 (payoffAt_mem_feasiblePayoffs hb hcl τ) (fun i => (H i).le) _)⟩

/-! ### Punishments with a new agreement -/

/-- The plan: play `c` forever. If player `i` alone deviates, then play `a i` for `L` rounds and
`b i` after that. -/
@[expose]
noncomputable def newAgreement (c : G.stage.Profile) (a b : N → G.stage.Profile) (L : ℕ) :
    G.Profile :=
  G.simpleProfile (fun _ => c) fun i => punishmentPath (a i) L fun _ => b i

omit [DecidableEq N] in
/-- If nobody deviates, then `c` is played forever. -/
theorem outcome_newAgreement (c : G.stage.Profile) (a b : N → G.stage.Profile) (L t : ℕ) :
    G.outcome (newAgreement c a b L) t = c := by
  rw [newAgreement, outcome_simpleProfile]

omit [DecidableEq N] in
private theorem tail_eq (hb : ∀ i, G.BoundedPayoff i) (a b : G.stage.Profile) (L t : ℕ) :
    G.tailPayoff (punishmentPath a L fun _ => b) t =
      fun i => (1 - G.discount ^ (L - t)) * G.stage.payoff a i +
        G.discount ^ (L - t) * G.stage.payoff b i := by
  have hc (i : N) : G.pathPayoff G.discount (fun _ => b) i = G.stage.payoff b i :=
    discountedAverage_const G.discount_nonneg G.discount_lt_one (G.stage.payoff b i)
  funext i
  rcases le_total t L with ht | ht
  · rw [tail_punishment _ _ _ _ ht, pathPayoff_punishmentPath _ _ _ _ (hb i), hc]
  · rw [tail_reward _ _ _ _ ht, Nat.sub_eq_zero_of_le ht]
    rw [pow_zero, sub_self, zero_mul, zero_add, one_mul]
    exact hc i

omit [DecidableEq N] in
/-- After each history, the payoffs are those of `c`, or those of the rest of a punishment. -/
theorem payoffAt_continuation_newAgreement (hb : ∀ i, G.BoundedPayoff i) (c : G.stage.Profile)
    (a b : N → G.stage.Profile) (L : ℕ) {t : ℕ} (h : G.History t) :
    G.payoffAt G.discount (G.continuation (newAgreement c a b L) h) = G.stage.payoff c ∨
      ∃ i, ∃ n ≤ L, G.payoffAt G.discount (G.continuation (newAgreement c a b L) h) =
        fun j => (1 - G.discount ^ n) * G.stage.payoff (a i) j +
          G.discount ^ n * G.stage.payoff (b i) j := by
  obtain ⟨k, s, hk⟩ := G.exists_payoffAt_continuation_simpleProfile (fun _ => c)
    (fun i => punishmentPath (a i) L fun _ => b i) h
  rw [newAgreement, hk]
  cases k with
  | none => exact .inl (funext fun i =>
      discountedAverage_const G.discount_nonneg G.discount_lt_one (G.stage.payoff c i))
  | some i => exact .inr ⟨i, L - s, Nat.sub_le _ _, tail_eq hb _ _ _ _⟩

/-- **Credible new agreements.** For each player `i`, let `b i` be the worst of the agreements `c`
and `b j`. Let all replies of `i` to `a i` be worse for `i` than `b i`, and let `a i` be at least as
good as `b i` for all others. Then for some length of the punishments and each large discount
factor, the plan is a subgame-perfect equilibrium. -/
theorem eventually_isSubgamePerfect_newAgreement [Finite N] {S : StrategicGame N ℝ}
    (hb : ∀ i, S.BoundedPayoff i) {c : S.Profile} {a b : N → S.Profile}
    (hc : ∀ i, S.payoff (b i) i ≤ S.payoff c i)
    (hmin : ∀ i j, S.payoff (b i) i ≤ S.payoff (b j) i)
    (hown : ∀ i, ∃ d < S.payoff (b i) i, ∀ x, S.payoff (deviate (a i) i x) i ≤ d)
    (hother : ∀ i j, j ≠ i → S.payoff (b i) j ≤ S.payoff (a i) j) :
    ∃ L : ℕ, ∀ᶠ δ in 𝓝[<] (1 : ℝ), ∀ (h₀ : 0 ≤ δ) (h₁ : δ < 1),
      (S.repeated δ h₀ h₁).IsSubgamePerfect (newAgreement (G := S.repeated δ h₀ h₁) c a b L) := by
  choose M hM using hb
  choose d hd hdev using hown
  have hu (i : N) : S.payoff (a i) i < S.payoff (b i) i :=
    (show S.payoff (a i) i ≤ d i by simpa using hdev i (a i i)).trans_lt (hd i)
  have hlarge : ∀ᶠ L : ℕ in atTop, ∀ i,
      M i - S.payoff (b i) i + 0 < L * (S.payoff (b i) i - S.payoff (a i) i) := by
    refine eventually_all.2 fun i => ?_
    have hpos := sub_pos.2 (hu i)
    exact (tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop
      ((M i - S.payoff (b i) i + 0) / (S.payoff (b i) i - S.payoff (a i) i)))).mono
        fun L h => (div_lt_iff₀ hpos).1 h
  obtain ⟨L, hL⟩ := hlarge.exists
  have hpen : ∀ᶠ δ in 𝓝[<] (1 : ℝ), ∀ i,
      d i < (1 - δ ^ L) * S.payoff (a i) i + δ ^ L * S.payoff (b i) i := by
    refine eventually_all.2 fun i => ?_
    have hcont : Continuous fun δ : ℝ =>
        (1 - δ ^ L) * S.payoff (a i) i + δ ^ L * S.payoff (b i) i := by fun_prop
    exact (hcont.continuousAt.eventually (lt_mem_nhds (by simpa using hd i))).filter_mono
      nhdsWithin_le_nhds
  refine ⟨L, ?_⟩
  filter_upwards [eventually_all.2 fun i => eventually_discounted_block_le (hL i), hpen]
    with δ h h' h₀ h₁
  let G := S.repeated δ h₀ h₁
  have hbG (i : N) : G.BoundedPayoff i := ⟨M i, hM i⟩
  have hpow (n : ℕ) : δ ^ n ≤ 1 := pow_le_one₀ h₀ h₁.le
  have hstart (i : N) : G.pathPayoff δ (punishmentPath (a i) L fun _ => b i) i =
      (1 - δ ^ L) * S.payoff (a i) i + δ ^ L * S.payoff (b i) i := by
    have := congrFun (tail_eq (G := G) hbG (a i) (b i) L 0) i
    rw [tailPayoff_zero] at this
    exact this
  -- A deviation never gives more than the worst agreement.
  have hsafe (e : S.Profile) (i : N) : (1 - δ) * S.payoff e i +
      δ * G.pathPayoff δ (punishmentPath (a i) L fun _ => b i) i ≤ S.payoff (b i) i := by
    have := mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hM i e)) (sub_nonneg.2 h₁.le)
    rw [hstart]
    linarith [h i]
  refine G.isSubgamePerfect_simpleProfile _ _ hbG (fun t i x => ?_) fun j t i x => ?_
  · refine (hsafe _ i).trans ((hc i).trans_eq ?_)
    exact (discountedAverage_const h₀ h₁ (S.payoff c i)).symm
  · have hval := congrFun (tail_eq (G := G) hbG (a j) (b j) L t) i
    change G.tailPayoff _ t i = (1 - δ ^ (L - t)) * S.payoff (a j) i +
      δ ^ (L - t) * S.payoff (b j) i at hval
    refine le_of_le_of_eq ?_ hval.symm
    by_cases hij : i = j
    · subst hij
      rcases lt_or_ge t L with ht | ht
      · have hpath : punishmentPath (a i) L (fun _ => b i) t = a i := ite_eq_left ht
        rw [hpath]
        change (1 - δ) * S.payoff (deviate (a i) i x) i + δ * G.pathPayoff δ _ i ≤ _
        rw [hstart]
        have h₂ := mul_le_mul_of_nonneg_left ((hdev i x).trans (h' i).le) (sub_nonneg.2 h₁.le)
        have h₃ := mul_le_mul_of_nonneg_right
          (pow_le_pow_of_le_one h₀ h₁.le (Nat.sub_le L t)) (sub_nonneg.2 (hu i).le)
        linarith
      · rw [Nat.sub_eq_zero_of_le ht]
        refine (hsafe _ i).trans_eq ?_
        ring
    · refine (hsafe _ i).trans ((hmin i j).trans ?_)
      have := mul_le_mul_of_nonneg_left (hother j i hij) (sub_nonneg.2 (hpow (L - t)))
      linarith

omit [DecidableEq N] in
/-- If `w` gives more to `j` than the efficient vector `v`, then `w` gives less to `i`. -/
private theorem lt_of_maximal {F : Set (N → ℝ)} {i j : N} (hN : ∀ k, k = i ∨ k = j) {v w : N → ℝ}
    (hv : Maximal (· ∈ F) v) (hw : w ∈ F) (h : v j < w j) : w i < v i := by
  by_contra hlt
  refine h.not_ge (hv.2 hw (fun k => ?_) j)
  rcases hN k with rfl | rfl
  exacts [not_lt.1 hlt, h.le]

omit [DecidableEq N] in
/-- Increase only the payoff of `i` until the vector is efficient. -/
private theorem exists_maximal {F : Set (N → ℝ)} (hF : IsCompact F) (hc : Convex ℝ F) {i j : N}
    (hN : ∀ k, k = i ∨ k = j) {v w : N → ℝ} (hv : Maximal (· ∈ F) v) (hw : w ∈ F)
    (h : v j < w j) : ∃ z, Maximal (· ∈ F) z ∧ z j = w j ∧ w i ≤ z i := by
  obtain ⟨z, ⟨hz, hzj⟩, hmax⟩ := (hF.inter_right (isClosed_eq (continuous_apply j)
    continuous_const : IsClosed {z : N → ℝ | z j = w j})).exists_isMaxOn ⟨w, hw, rfl⟩
      (continuous_apply i).continuousOn
  have hzj : z j = w j := hzj
  refine ⟨z, ⟨hz, fun y hy hzy => ?_⟩, hzj, hmax ⟨hw, rfl⟩⟩
  have hvz : z i < v i := lt_of_maximal hN hv hz (h.trans_eq hzj.symm)
  have hj : y j = z j := by
    refine le_antisymm (not_lt.1 fun hlt => ?_) (hzy j)
    -- Otherwise a mixture of `y` and `v` is better for `i`.
    have h₁ : 0 < y j - v j := by linarith
    have h₂ : 0 < (y j - w j) / (y j - v j) := div_pos (by linarith) h₁
    have h₃ : 0 ≤ (w j - v j) / (y j - v j) := div_nonneg (by linarith) h₁.le
    have h₄ : (w j - v j) / (y j - v j) + (y j - w j) / (y j - v j) = 1 := by
      rw [← add_div, div_eq_one_iff_eq h₁.ne']
      ring
    have h₅ := hmax (show _ ∈ F ∩ {z : N → ℝ | z j = w j} from ⟨hc hy hv.1 h₃ h₂.le h₄, by
      change (w j - v j) / (y j - v j) * y j + (y j - w j) / (y j - v j) * v j = w j
      field_simp
      ring⟩)
    have h₅ : (w j - v j) / (y j - v j) * y i + (y j - w j) / (y j - v j) * v i ≤ z i := h₅
    have h₆ := mul_le_mul_of_nonneg_left (hzy i) h₃
    have h₇ := mul_lt_mul_of_pos_left hvz h₂
    have h₈ : (w j - v j) / (y j - v j) * z i + (y j - w j) / (y j - v j) * z i = z i := by
      rw [← add_mul, h₄, one_mul]
    linarith
  intro k
  rcases hN k with rfl | rfl
  exacts [hmax ⟨hy, hj.trans hzj⟩, hj.le]

/-- **Strongly renegotiation-proof cooperation.** Two players have compact sets of actions and
continuous payoffs. Let `c` and the agreements `b i` be efficient, and let player `i` like `c` at
least as much as `b i`. Let all replies of `i` to `a i` be worse for `i` than `b i`, and let `a i`
be at least as good as `b i` for the other player. Let `b i` be the worst efficient agreement for
`i`: an efficient vector `v` with less for `i` cannot be protected, because no actions hold `i` down
to `v i` and give at least `v j` to the other player `j`. Then for each large discount factor, some
strongly renegotiation-proof equilibrium plays `c` forever.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), Proposition 4.6.3. There,
all feasible payoffs belong to pure actions, and `b i` is the worst efficient equilibrium for
`i`. -/
theorem eventually_isStronglyRenegotiationProof {S : StrategicGame N ℝ}
    [∀ i, TopologicalSpace (S.strategy i)] [∀ i, CompactSpace (S.strategy i)]
    (hN : Nat.card N = 2) (hcont : Continuous S.payoff) {c : S.Profile} {a b : N → S.Profile}
    (hceff : Maximal (· ∈ S.feasiblePayoffs) (S.payoff c))
    (hbeff : ∀ i, Maximal (· ∈ S.feasiblePayoffs) (S.payoff (b i)))
    (hc : ∀ i, S.payoff (b i) i ≤ S.payoff c i)
    (hown : ∀ i, ∃ d < S.payoff (b i) i, ∀ x, S.payoff (deviate (a i) i x) i ≤ d)
    (hother : ∀ i j, j ≠ i → S.payoff (b i) j ≤ S.payoff (a i) j)
    (hworst : ∀ i j, j ≠ i → ∀ v, Maximal (· ∈ S.feasiblePayoffs) v → v i < S.payoff (b i) i →
      ∀ e : S.Profile, (∀ x, S.payoff (deviate e i x) i ≤ v i) → S.payoff e j < v j) :
    ∀ᶠ δ in 𝓝[<] (1 : ℝ), ∀ (h₀ : 0 ≤ δ) (h₁ : δ < 1), ∃ σ,
      (S.repeated δ h₀ h₁).IsStronglyRenegotiationProof σ ∧
        ∀ t, (S.repeated δ h₀ h₁).outcome σ t = c := by
  have : Finite N := Nat.finite_of_card_ne_zero (by omega)
  let := Fintype.ofFinite N
  have hpair (i : N) : ∃ j, j ≠ i ∧ ∀ k, k = i ∨ k = j := by
    obtain ⟨x, y, hxy, hu⟩ := Nat.card_eq_two_iff.1 hN
    have hk (k : N) : k = x ∨ k = y := by
      have : k ∈ ({x, y} : Set N) := by rw [hu]; trivial
      simpa using this
    rcases hk i with rfl | rfl
    exacts [⟨y, hxy.symm, hk⟩, ⟨x, hxy, fun k => (hk k).symm⟩]
  have hbd := S.boundedPayoff_of_continuous hcont
  have hF : IsCompact S.feasiblePayoffs := isCompact_convexHull (isCompact_range hcont)
  have hconv : Convex ℝ S.feasiblePayoffs := convex_convexHull ℝ _
  have hmem (e : S.Profile) : S.payoff e ∈ S.feasiblePayoffs := subset_convexHull ℝ _ ⟨e, rfl⟩
  have hmin (i j : N) : S.payoff (b i) i ≤ S.payoff (b j) i := by
    by_cases hij : i = j
    · rw [hij]
    obtain ⟨k, -, hk⟩ := hpair i
    obtain rfl := (hk j).resolve_left (Ne.symm hij)
    by_contra hlt
    exact (hc j).not_gt (lt_of_maximal (fun k => (hk k).symm) (hbeff j) (hmem c)
      ((not_le.1 hlt).trans_le (hc i)))
  obtain ⟨L, hL⟩ := eventually_isSubgamePerfect_newAgreement hbd hc hmin hown hother
  filter_upwards [hL] with δ hδ h₀ h₁
  let G := S.repeated δ h₀ h₁
  have hpow (n : ℕ) : δ ^ n ≤ 1 := pow_le_one₀ h₀ h₁.le
  have hbG : ∀ i, G.BoundedPayoff i := hbd
  have hfeas (τ : G.Profile) : G.payoffAt δ τ ∈ S.feasiblePayoffs :=
    payoffAt_mem_feasiblePayoffs (G := G) hbG hF.isClosed τ
  have hcase {t : ℕ} (h : G.History t) :
      G.payoffAt δ (G.continuation (newAgreement (G := G) c a b L) h) = S.payoff c ∨
        ∃ i, ∃ n ≤ L, G.payoffAt δ (G.continuation (newAgreement (G := G) c a b L) h) =
          fun j => (1 - δ ^ n) * S.payoff (a i) j + δ ^ n * S.payoff (b i) j :=
    payoffAt_continuation_newAgreement (G := G) hbG c a b L h
  -- No feasible vector is better than `c` for all players.
  have hctop (w : N → ℝ) (hw : w ∈ S.feasiblePayoffs) : ¬ ∀ k, S.payoff c k < w k := by
    intro H
    have i : N := (Nat.card_pos_iff.1 (by omega)).1.some
    exact (H i).not_ge (hceff.2 hw (fun k => (H k).le) i)
  have hge (i j : N) (hj : j ≠ i) (n : ℕ) : S.payoff (b i) j ≤
      (1 - δ ^ n) * S.payoff (a i) j + δ ^ n * S.payoff (b i) j := by
    have := mul_le_mul_of_nonneg_left (hother i j hj) (sub_nonneg.2 (hpow n))
    linarith
  refine ⟨newAgreement (G := G) c a b L, ⟨⟨hδ h₀ h₁, fun t t' h h' H => ?_⟩,
    fun t h τ hτ H => ?_⟩, outcome_newAgreement (G := G) c a b L⟩
  · change ∀ k, G.payoffAt δ _ k < G.payoffAt δ _ k at H
    rcases hcase h with h₂ | ⟨i, n, -, h₂⟩
    · rw [h₂] at H
      exact hctop _ (hfeas _) H
    · obtain ⟨j, hj, hk⟩ := hpair i
      rcases hcase h' with h₃ | ⟨i', n', -, h₃⟩
      · rw [h₂, h₃] at H
        exact (hc i).not_gt (lt_of_maximal hk (hbeff i) (hmem c)
          ((hge i j hj n).trans_lt (H j)))
      · rw [h₂, h₃] at H
        rcases hk i' with rfl | rfl
        · have hi := H i'
          have hu : S.payoff (a i') i' < S.payoff (b i') i' := by
            obtain ⟨d, hd, hdev⟩ := hown i'
            exact (show S.payoff (a i') i' ≤ d by simpa using hdev (a i' i')).trans_lt hd
          have h₄ : δ ^ n < δ ^ n' := by
            by_contra hlt
            have := mul_le_mul_of_nonneg_right (not_lt.1 hlt) (sub_nonneg.2 hu.le)
            linarith
          have := mul_le_mul_of_nonneg_right h₄.le (sub_nonneg.2 (hother i' j hj))
          linarith [H j]
        · obtain ⟨d, hd, hdev⟩ := hown i'
          have hu : S.payoff (a i') i' ≤ S.payoff (b i') i' :=
            (show S.payoff (a i') i' ≤ d by simpa using hdev (a i' i')).trans hd.le
          have := mul_le_mul_of_nonneg_left hu (sub_nonneg.2 (hpow n'))
          linarith [H i', hge i i' hj n, hmin i' i]
  · change ∀ k, G.payoffAt δ _ k < G.payoffAt δ τ k at H
    rcases hcase h with h₂ | ⟨i, n, -, h₂⟩
    · rw [h₂] at H
      exact hctop _ (hfeas _) H
    · obtain ⟨j, hj, hk⟩ := hpair i
      rw [h₂] at H
      have hlt := (hge i j hj n).trans_lt (H j)
      obtain ⟨z, hz, hzj, hzi⟩ := exists_maximal hF hconv hk (hbeff i) (hfeas τ) hlt
      obtain ⟨e, he, he'⟩ := hτ.exists_punishment_of_continuous hcont hk
      exact (hworst i j hj z hz (lt_of_maximal hk (hbeff i) hz.1 (hlt.trans_eq hzj.symm)) e
        fun x => (he x).trans hzi).not_ge (hzj.trans_le he')

end RepeatedGame

end

end GameTheoryLib
