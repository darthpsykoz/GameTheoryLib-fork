module

public import GameTheoryLib.Repeated.Discounted.NashReversion
public import GameTheoryLib.Repeated.Discounted.PureFolk

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Fintype.Lattice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.ProperSpace.Real
import Mathlib.Topology.Order.Compact

/-!
# Agreements that nobody wants to renegotiate

After a deviation, the players could say: let us forget about the punishment and start again. This
is tempting if the punishment is bad for everybody. In a weakly renegotiation-proof equilibrium,
this cannot happen: for no two histories, all players prefer what follows after the first one.

* A return to a bad equilibrium of the stage game is not renegotiation proof
  (`not_isWeaklyRenegotiationProof_nashReversion`).
* A profile `c` can be played forever if each player can be punished in such a way that all others
  get at least as much as from `c` (`eventually_isWeaklyRenegotiationProof`). So the others have no
  reason to stop the punishment.
* For two players and finitely many actions, such punishments are also necessary
  (`IsWeaklyRenegotiationProof.exists_punishment`).
-/

namespace GameTheoryLib.RepeatedGame

public section

open Filter MathlibExtras StrategicGame
open scoped Topology

variable {N : Type*} [DecidableEq N] {G : RepeatedGame N} {σ : G.Profile}

variable (G) in
/-- A subgame-perfect equilibrium is weakly renegotiation proof if there are no two histories such
that what follows after the second one is better for all players.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), Definition 4.6.2. -/
@[expose]
def IsWeaklyRenegotiationProof (σ : G.Profile) : Prop :=
  G.IsSubgamePerfect σ ∧ ∀ (t t' : ℕ) (h : G.History t) (h' : G.History t'),
    ¬ ∀ i, G.payoffAt G.discount (G.continuation σ h) i <
      G.payoffAt G.discount (G.continuation σ h') i

/-- To play an equilibrium of the stage game after each history is weakly renegotiation proof.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), p. 134. -/
theorem isWeaklyRenegotiationProof_const [Nonempty N] (hb : ∀ i, G.BoundedPayoff i)
    {e : G.stage.Profile} (he : G.stage.IsNashEquilibrium e) :
    G.IsWeaklyRenegotiationProof (G.nashReversion e e) := by
  refine ⟨(G.isSubgamePerfect_nashReversion_iff hb he fun _ => le_rfl).2 fun i x => ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_left (he i x) (sub_nonneg.2 G.discount_lt_one.le)
    linarith
  · intro t t' h h' H
    have i : N := Classical.arbitrary N
    have := H i
    rw [payoffAt_continuation_nashReversion _ _ _ G.discount_nonneg G.discount_lt_one,
      payoffAt_continuation_nashReversion _ _ _ G.discount_nonneg G.discount_lt_one,
      ite_self, ite_self] at this
    exact this.false

/-- **A bad threat for everybody is not renegotiation proof.** If the players return to `p` after a
deviation from `a`, and `p` is worse than `a` for all players, then they want to start again.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), Example 4.6.3, for the
prisoners' dilemma. -/
theorem not_isWeaklyRenegotiationProof_nashReversion [Nonempty N] {a p : G.stage.Profile}
    (hp : ∀ i, G.stage.payoff p i < G.stage.payoff a i) :
    ¬ G.IsWeaklyRenegotiationProof (G.nashReversion a p) := by
  rintro ⟨-, h⟩
  have hne : p ≠ a := by
    rintro rfl
    exact (hp (Classical.arbitrary N)).false
  refine h 1 0 (fun _ => p) Fin.elim0 fun i => ?_
  rw [payoffAt_continuation_nashReversion _ _ _ G.discount_nonneg G.discount_lt_one,
    payoffAt_continuation_nashReversion _ _ _ G.discount_nonneg G.discount_lt_one,
    ite_eq_right fun h => hne (h 0), ite_eq_left fun k => k.elim0]
  exact hp i

/-! ### Punishments that are good for the others -/

/-- The plan: play `c` forever. If player `i` alone deviates, then play `a i` for `L` rounds and
return to `c`. -/
@[expose]
noncomputable def penance (c : G.stage.Profile) (a : N → G.stage.Profile) (L : ℕ) : G.Profile :=
  G.simpleProfile (fun _ => c) fun i => punishmentPath (a i) L fun _ => c

omit [DecidableEq N] in
/-- If nobody deviates, then `c` is played forever. -/
theorem outcome_penance (c : G.stage.Profile) (a : N → G.stage.Profile) (L t : ℕ) :
    G.outcome (penance c a L) t = c := by
  rw [penance, outcome_simpleProfile]

/-- **A test for a fixed discount factor.** Let `a i` be worse than `c` for player `i`, and not
worse for the others. The plan `penance c a L` is weakly renegotiation proof under three conditions.
Nobody gains by a deviation from `c`. A player who is punished has no reply that is better than the
whole punishment. And nobody gains by a deviation from the punishment of another player. -/
theorem isWeaklyRenegotiationProof_penance [Nontrivial N] (hb : ∀ i, G.BoundedPayoff i)
    {c : G.stage.Profile} {a : N → G.stage.Profile} {L : ℕ}
    (hown : ∀ i, G.stage.payoff (a i) i < G.stage.payoff c i)
    (hother : ∀ i j, j ≠ i → G.stage.payoff c j ≤ G.stage.payoff (a i) j)
    (hmain : ∀ i x, (1 - G.discount) * G.stage.payoff (deviate c i x) i + G.discount *
      ((1 - G.discount ^ L) * G.stage.payoff (a i) i + G.discount ^ L * G.stage.payoff c i) ≤
        G.stage.payoff c i)
    (hpunished : ∀ i x, G.stage.payoff (deviate (a i) i x) i ≤
      (1 - G.discount ^ L) * G.stage.payoff (a i) i + G.discount ^ L * G.stage.payoff c i)
    (hpunish : ∀ i j, j ≠ i → ∀ x, (1 - G.discount) * G.stage.payoff (deviate (a i) j x) j +
      G.discount * ((1 - G.discount ^ L) * G.stage.payoff (a j) j +
        G.discount ^ L * G.stage.payoff c j) ≤ G.stage.payoff c j) :
    G.IsWeaklyRenegotiationProof (penance c a L) := by
  have h₀ := G.discount_nonneg
  have h₁ := sub_pos.2 G.discount_lt_one
  have hpow (n : ℕ) : G.discount ^ n ≤ 1 := pow_le_one₀ h₀ G.discount_lt_one.le
  have hc (i : N) (t : ℕ) : G.tailPayoff (fun _ => c) t i = G.stage.payoff c i :=
    discountedAverage_const h₀ G.discount_lt_one (G.stage.payoff c i)
  have hc₀ (i : N) : G.pathPayoff G.discount (fun _ => c) i = G.stage.payoff c i :=
    discountedAverage_const h₀ G.discount_lt_one (G.stage.payoff c i)
  -- The payoffs during and after a punishment.
  have hp (i : N) (t : ℕ) : ∃ n ≤ L, (t < L → 1 ≤ n) ∧
      ((t < L ∧ punishmentPath (a i) L (fun _ => c) t = a i) ∨
        (n = 0 ∧ punishmentPath (a i) L (fun _ => c) t = c)) ∧
      ∀ j, G.tailPayoff (punishmentPath (a i) L fun _ => c) t j =
        (1 - G.discount ^ n) * G.stage.payoff (a i) j + G.discount ^ n * G.stage.payoff c j := by
    rcases lt_or_ge t L with ht | ht
    · refine ⟨L - t, by omega, fun _ => by omega, .inl ⟨ht, ite_eq_left ht⟩, fun j => ?_⟩
      rw [tail_punishment _ _ _ _ ht.le, pathPayoff_punishmentPath _ _ _ _ (hb j), hc₀]
    · refine ⟨0, by omega, fun h => by omega, .inr ⟨rfl, ite_eq_right (by omega)⟩, fun j => ?_⟩
      rw [tail_reward _ _ _ _ ht, hc]
      simp
  have hstart (i : N) : G.pathPayoff G.discount (punishmentPath (a i) L fun _ => c) i =
      (1 - G.discount ^ L) * G.stage.payoff (a i) i + G.discount ^ L * G.stage.payoff c i := by
    rw [pathPayoff_punishmentPath _ _ _ _ (hb i), hc₀]
  constructor
  · refine G.isSubgamePerfect_simpleProfile _ _ hb (fun t i x => ?_) fun j t i x => ?_
    · rw [hc, hstart]
      exact hmain i x
    · obtain ⟨n, hn, -, hcase, hval⟩ := hp j t
      rw [hval, hstart]
      rcases hcase with ⟨-, hpath⟩ | ⟨rfl, hpath⟩
      · rw [hpath]
        by_cases hij : i = j
        · subst hij
          have h₂ := mul_le_mul_of_nonneg_left (hpunished i x) h₁.le
          have h₃ := mul_le_mul_of_nonneg_right
            (pow_le_pow_of_le_one h₀ G.discount_lt_one.le hn) (sub_nonneg.2 (hown i).le)
          linarith
        · have h₂ := mul_le_mul_of_nonneg_left (hother j i hij) (sub_nonneg.2 (hpow n))
          linarith [hpunish j i hij x]
      · rw [hpath]
        simpa using hmain i x
  · -- No two of these payoffs are strictly ranked.
    intro t t' h h' H
    obtain ⟨k, s, hk⟩ := G.exists_payoffAt_continuation_simpleProfile (fun _ => c)
      (fun i => punishmentPath (a i) L fun _ => c) h
    obtain ⟨k', s', hk'⟩ := G.exists_payoffAt_continuation_simpleProfile (fun _ => c)
      (fun i => punishmentPath (a i) L fun _ => c) h'
    simp only [penance, hk, hk'] at H
    -- A player who is not punished gets at least as much as from `c`.
    have hge (k : Option N) (s : ℕ) (j : N) (hj : k ≠ some j) : G.stage.payoff c j ≤
        G.tailPayoff (k.elim (fun _ => c) fun i => punishmentPath (a i) L fun _ => c) s j := by
      cases k with
      | none => exact (hc j s).ge
      | some i =>
        obtain ⟨n, -, -, -, hval⟩ := hp i s
        have := mul_le_mul_of_nonneg_left (hother i j fun h => hj (by rw [h]))
          (sub_nonneg.2 (hpow n))
        change _ ≤ G.tailPayoff (punishmentPath (a i) L fun _ => c) s j
        rw [hval]
        linarith
    -- A player who is punished gets at most as much as from `c`.
    have hle (i : N) (s : ℕ) :
        G.tailPayoff (punishmentPath (a i) L fun _ => c) s i ≤ G.stage.payoff c i := by
      obtain ⟨n, -, -, -, hval⟩ := hp i s
      have := mul_le_mul_of_nonneg_left (hown i).le (sub_nonneg.2 (hpow n))
      rw [hval]
      linarith
    cases k' with
    | none =>
      obtain ⟨j, hj⟩ : ∃ j, k ≠ some j := by
        cases k with
        | none => exact ⟨Classical.arbitrary N, by simp⟩
        | some i => exact (exists_ne i).imp fun j hj h => hj (Option.some.inj h).symm
      exact ((hge k s j hj).trans_lt (H j)).not_ge (hc j s').le
    | some i =>
      by_cases hk : k = some i
      · subst hk
        -- The same player is punished. Compare this player and another one.
        obtain ⟨j, hj⟩ := exists_ne i
        obtain ⟨n, -, -, -, hval⟩ := hp i s
        obtain ⟨n', -, -, -, hval'⟩ := hp i s'
        have h₂ : G.tailPayoff (punishmentPath (a i) L fun _ => c) s i <
          G.tailPayoff (punishmentPath (a i) L fun _ => c) s' i := H i
        have h₃ : G.tailPayoff (punishmentPath (a i) L fun _ => c) s j <
          G.tailPayoff (punishmentPath (a i) L fun _ => c) s' j := H j
        rw [hval, hval'] at h₂ h₃
        have h₄ : G.discount ^ n < G.discount ^ n' := by
          by_contra hlt
          have := mul_le_mul_of_nonneg_right (not_lt.1 hlt) (sub_nonneg.2 (hown i).le)
          linarith
        have := mul_le_mul_of_nonneg_right h₄.le (sub_nonneg.2 (hother i j hj))
        linarith
      · exact ((hge k s i hk).trans_lt (H i)).not_ge (hle i s')

/-- **Cooperation that is renegotiation proof.** For each player `i`, let all replies of `i` to
`a i` be worse for `i` than `c`, and let `a i` be at least as good as `c` for all others. Then for
each large discount factor, some weakly renegotiation-proof equilibrium plays `c` forever.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), Proposition 4.6.2, for two
players. -/
theorem eventually_isWeaklyRenegotiationProof [Finite N] [Nontrivial N] {S : StrategicGame N ℝ}
    (hb : ∀ i, S.BoundedPayoff i) {c : S.Profile} {a : N → S.Profile}
    (hown : ∀ i, ∃ d < S.payoff c i, ∀ x, S.payoff (deviate (a i) i x) i ≤ d)
    (hother : ∀ i j, j ≠ i → S.payoff c j ≤ S.payoff (a i) j) :
    ∀ᶠ δ in 𝓝[<] (1 : ℝ), ∀ (h₀ : 0 ≤ δ) (h₁ : δ < 1), ∃ σ,
      (S.repeated δ h₀ h₁).IsWeaklyRenegotiationProof σ ∧
        ∀ t, (S.repeated δ h₀ h₁).outcome σ t = c := by
  choose M hM using hb
  choose d hd hdev using hown
  have hu (i : N) : S.payoff (a i) i < S.payoff c i :=
    (show S.payoff (a i) i ≤ d i by simpa using hdev i (a i i)).trans_lt (hd i)
  have hlarge : ∀ᶠ L : ℕ in atTop, ∀ i,
      M i - S.payoff c i + 0 < L * (S.payoff c i - S.payoff (a i) i) := by
    refine eventually_all.2 fun i => ?_
    have hpos := sub_pos.2 (hu i)
    exact (tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop
      ((M i - S.payoff c i + 0) / (S.payoff c i - S.payoff (a i) i)))).mono
        fun L h => (div_lt_iff₀ hpos).1 h
  obtain ⟨L, hL⟩ := hlarge.exists
  have hpen : ∀ᶠ δ in 𝓝[<] (1 : ℝ), ∀ i,
      d i < (1 - δ ^ L) * S.payoff (a i) i + δ ^ L * S.payoff c i := by
    refine eventually_all.2 fun i => ?_
    have hcont : Continuous fun δ : ℝ =>
        (1 - δ ^ L) * S.payoff (a i) i + δ ^ L * S.payoff c i := by fun_prop
    exact (hcont.continuousAt.eventually (lt_mem_nhds (by simpa using hd i))).filter_mono
      nhdsWithin_le_nhds
  filter_upwards [eventually_all.2 fun i => eventually_discounted_block_le (hL i), hpen]
    with δ h h' h₀ h₁
  have hsafe (b : S.Profile) (i : N) : (1 - δ) * S.payoff b i +
      δ * ((1 - δ ^ L) * S.payoff (a i) i + δ ^ L * S.payoff c i) ≤ S.payoff c i := by
    have := mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hM i b)) (sub_nonneg.2 h₁.le)
    linarith [h i]
  exact ⟨penance (G := S.repeated δ h₀ h₁) c a L, isWeaklyRenegotiationProof_penance
    (fun i => ⟨M i, hM i⟩) hu hother (fun i x => hsafe _ i)
    (fun i x => (hdev i x).trans (h' i).le) (fun i j _ x => hsafe _ j),
      outcome_penance (G := S.repeated δ h₀ h₁) c a L⟩

/-! ### Such punishments are necessary -/

/-- **The punishments are necessary.** Let there be two players `i` and `j` with compact sets of
actions and continuous payoffs. In a weakly renegotiation-proof equilibrium, let `i` and `j` get
`v i` and `v j`. Then there are actions such that `i` has no reply with more than `v i`, and `j`
gets at least `v j`.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), Proposition 4.6.2. The book
refers to Farrell and Maskin (1989) for the proof. -/
theorem IsWeaklyRenegotiationProof.exists_punishment_of_continuous
    [∀ k, TopologicalSpace (G.stage.strategy k)] [∀ k, CompactSpace (G.stage.strategy k)]
    (hcont : Continuous G.stage.payoff) {i j : N} (hN : ∀ k, k = i ∨ k = j)
    (hσ : G.IsWeaklyRenegotiationProof σ) :
    ∃ a : G.stage.Profile,
      (∀ x, G.stage.payoff (deviate a i x) i ≤ G.payoffAt G.discount σ i) ∧
        G.payoffAt G.discount σ j ≤ G.stage.payoff a j := by
  have h₀ := G.discount_nonneg
  have h₁ := sub_pos.2 G.discount_lt_one
  have hb := G.stage.boundedPayoff_of_continuous hcont
  let H := Σ t : ℕ, G.History t
  let V : H → ℝ × ℝ := fun h => (G.payoffAt G.discount (G.continuation σ h.2) i,
    G.payoffAt G.discount (G.continuation σ h.2) j)
  have hrank (h h' : H) : ¬((V h).1 < (V h').1 ∧ (V h).2 < (V h').2) := by
    rintro ⟨h₂, h₃⟩
    refine hσ.2 _ _ h.2 h'.2 fun k => ?_
    rcases hN k with rfl | rfl
    exacts [h₂, h₃]
  let start : H := ⟨0, Fin.elim0⟩
  have hstart : V start = (G.payoffAt G.discount σ i, G.payoffAt G.discount σ j) := by
    simp only [V, start, continuation_empty]
  -- The limits of the continuation payoffs are a compact set.
  let C := closure (Set.range V)
  have hmem (h : H) : V h ∈ C := subset_closure ⟨h, rfl⟩
  have hC : IsCompact C := by
    obtain ⟨Mi, hMi⟩ := hb i
    obtain ⟨Mj, hMj⟩ := hb j
    refine (isCompact_Icc (a := (-Mi, -Mj)) (b := (Mi, Mj))).of_isClosed_subset isClosed_closure
      (closure_minimal ?_ isClosed_Icc)
    rintro _ ⟨h, rfl⟩
    have h₂ := abs_le.1 (G.abs_payoffAt_le h₀ G.discount_lt_one hMi (G.continuation σ h.2))
    have h₃ := abs_le.1 (G.abs_payoffAt_le h₀ G.discount_lt_one hMj (G.continuation σ h.2))
    exact ⟨⟨h₂.1, h₃.1⟩, ⟨h₂.2, h₃.2⟩⟩
  -- Take the worst limit for `i`, and among these the best one for `j`.
  obtain ⟨m, hm, hmin⟩ := hC.exists_isMinOn ⟨_, hmem start⟩ continuous_fst.continuousOn
  obtain ⟨z, ⟨hz, hzm⟩, hmax⟩ := (hC.inter_right (isClosed_eq continuous_fst continuous_const :
    IsClosed {w : ℝ × ℝ | w.1 = m.1})).exists_isMaxOn ⟨m, hm, rfl⟩ continuous_snd.continuousOn
  have hzm : z.1 = m.1 := hzm
  have hz₁ (w : ℝ × ℝ) (hw : w ∈ C) : z.1 ≤ w.1 := hzm.trans_le (hmin hw)
  have hz₂ (w : ℝ × ℝ) (hw : w ∈ C) (h : w.1 = z.1) : w.2 ≤ z.2 := hmax ⟨hw, h.trans hzm⟩
  -- Some ultrafilter of histories has these limit payoffs.
  have : (comap V (𝓝 z)).NeBot := comap_neBot_iff_frequently.2 (mem_closure_iff_frequently.1 hz)
  let U : Ultrafilter H := .of (comap V (𝓝 z))
  have hU : Tendsto V U (𝓝 z) := tendsto_comap.mono_left (Ultrafilter.of_le _)
  -- Along this ultrafilter, the prescribed actions have a limit `a`.
  obtain ⟨a, -, ha⟩ := isCompact_univ.ultrafilter_le_nhds (U.map fun h : H => G.action σ h.2)
    (le_principal_iff.2 univ_mem)
  have ha : Tendsto (fun h : H => G.action σ h.2) U (𝓝 a) := ha
  have hpay (k : N) : Continuous fun b : G.stage.Profile => G.stage.payoff b k :=
    (continuous_apply k).comp hcont
  let next : H → H := fun h => ⟨h.1 + 1, Fin.snoc h.2 (G.action σ h.2)⟩
  obtain ⟨z', hz', hU'⟩ := hC.ultrafilter_le_nhds (U.map fun h => V (next h))
    (le_principal_iff.2
      (show ∀ᶠ h in U, V (next h) ∈ C from .of_forall fun h => hmem (next h)))
  have hU' : Tendsto (fun h => V (next h)) U (𝓝 z') := hU'
  have hbell (k : N) (h : H) : G.payoffAt G.discount (G.continuation σ h.2) k =
      (1 - G.discount) * G.stage.payoff (G.action σ h.2) k +
        G.discount * G.payoffAt G.discount (G.continuation σ (next h).2) k := by
    have h₂ : G.outcome (G.continuation σ h.2) 0 = G.action σ h.2 := by simp
    rw [G.payoffAt_eq h₀ G.discount_lt_one (hb k), h₂, ← continuation_snoc]
  have hlim : z.2 = (1 - G.discount) * G.stage.payoff a j + G.discount * z'.2 := by
    refine tendsto_nhds_unique ((continuous_snd.tendsto _).comp hU) (Tendsto.congr' ?_
      ((((hpay j).tendsto a).comp ha).const_mul (1 - G.discount) |>.add
        (((continuous_snd.tendsto _).comp hU').const_mul G.discount)))
    exact .of_forall fun h => (hbell j h).symm
  -- No limit payoff is better for both players than another one.
  have hz'₂ : z'.2 ≤ z.2 := by
    rcases (hz₁ z' hz').eq_or_lt with h | h
    · exact hz₂ z' hz' h.symm
    · by_contra hlt
      have h₂ := (((continuous_fst.tendsto _).comp hU).eventually_lt
        ((continuous_fst.tendsto _).comp hU') h).and
          (((continuous_snd.tendsto _).comp hU).eventually_lt
            ((continuous_snd.tendsto _).comp hU') (not_le.1 hlt))
      obtain ⟨h, hh⟩ := h₂.exists
      exact hrank _ _ hh
  have hvj : G.payoffAt G.discount σ j ≤ z.2 := by
    have h₂ := hmem start
    rw [hstart] at h₂
    rcases (hz₁ _ h₂).eq_or_lt with h | h
    · exact hz₂ _ h₂ h.symm
    · by_contra hlt
      have h₃ := (((continuous_fst.tendsto _).comp hU).eventually_lt_const h).and
        (((continuous_snd.tendsto _).comp hU).eventually_lt_const (not_le.1 hlt))
      obtain ⟨h, hh⟩ := h₃.exists
      exact hrank h start (by rw [hstart]; exact hh)
  have hvi : z.1 ≤ G.payoffAt G.discount σ i := by
    have h₂ := hz₁ _ (hmem start)
    rwa [hstart] at h₂
  refine ⟨a, fun x => ?_, ?_⟩
  · refine le_trans ?_ hvi
    have key : (1 - G.discount) * G.stage.payoff (deviate a i x) i + G.discount * z.1 ≤ z.1 := by
      have hdev : Continuous fun b : G.stage.Profile => G.stage.payoff (deviate b i x) i :=
        (hpay i).comp (continuous_id.update i continuous_const)
      refine le_of_tendsto_of_tendsto' ((((hdev.tendsto a).comp ha).const_mul
        (1 - G.discount)).add_const (G.discount * z.1)) ((continuous_fst.tendsto _).comp hU)
          fun h => ?_
      have h₂ := (G.isSubgamePerfect_iff_noOneShotGain hb σ).1 hσ.1 i h.1 h.2 x
      have h₃ := mul_le_mul_of_nonneg_left
        (hz₁ _ (hmem ⟨h.1 + 1, Fin.snoc h.2 (deviate (G.action σ h.2) i x)⟩)) h₀
      exact (add_le_add_right h₃ _).trans h₂
    refine le_of_mul_le_mul_left ?_ h₁
    linarith
  · refine hvj.trans (le_of_mul_le_mul_left ?_ h₁)
    have := mul_le_mul_of_nonneg_left hz'₂ h₀
    linarith

/-- The same punishments exist if there are finitely many action profiles.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), Proposition 4.6.2. -/
theorem IsWeaklyRenegotiationProof.exists_punishment [Finite G.stage.Profile] {i j : N}
    (hN : ∀ k, k = i ∨ k = j) (hσ : G.IsWeaklyRenegotiationProof σ) :
    ∃ a : G.stage.Profile,
      (∀ x, G.stage.payoff (deviate a i x) i ≤ G.payoffAt G.discount σ i) ∧
        G.payoffAt G.discount σ j ≤ G.stage.payoff a j := by
  have : Finite N := Finite.of_surjective (fun b : Bool => if b then i else j) fun k => by
    rcases hN k with rfl | rfl
    exacts [⟨true, rfl⟩, ⟨false, rfl⟩]
  have hfin (k : N) : Finite (G.stage.strategy k) :=
    Finite.of_surjective (fun a : G.stage.Profile => a k) fun x =>
      ⟨deviate (G.outcome σ 0) k x, by simp [deviate]⟩
  let (k : N) : TopologicalSpace (G.stage.strategy k) := ⊥
  have (k : N) : DiscreteTopology (G.stage.strategy k) := ⟨rfl⟩
  exact hσ.exists_punishment_of_continuous continuous_of_discreteTopology hN

end

end GameTheoryLib.RepeatedGame
