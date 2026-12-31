module

public import Mathlib.Data.Set.Countable
public import Mathlib.Order.CompleteLattice.Basic
public import Mathlib.Topology.Constructions

import Mathlib.Data.Nat.Nth
import Mathlib.Topology.MetricSpace.PiNat

/-!
# Infinite games of perfect information

Two players choose elements of a set `P`, one after the other, and they see all earlier choices. The
first player moves at the times in a set `T`, and the second player at all other times. In the usual
order, `T` is the set of even numbers. The game never ends, and its outcome is a sequence in `P`.

The first player wins if the sequence lies in a target set `X`. If `X` is closed or open in the
product topology, then one of the players can always win (Gale & Stewart). So games with a real
payoff have a value if the sets below each level are open or closed. This covers finite games.

If the target is countable and the second player moves infinitely often, then the second player can
avoid it.
-/

namespace GameTheoryLib.InfiniteGame

@[expose] public section

variable {P : Type*}

/-- The first `n` choices. -/
def history (p : ℕ → P) (n : ℕ) : List P := (List.range n).map p

@[simp]
theorem history_zero (p : ℕ → P) : history p 0 = [] := rfl

/-- One more choice is added at the end. -/
theorem history_succ (p : ℕ → P) (n : ℕ) : history p (n + 1) = history p n ++ [p n] := by
  simp [history, List.range_succ]

@[simp]
theorem length_history (p : ℕ → P) (n : ℕ) : (history p n).length = n := by
  simp [history]

/-- Two histories are the same if and only if all choices are the same. -/
theorem history_eq_iff {p q : ℕ → P} {n : ℕ} : history p n = history q n ↔ ∀ k < n, p k = q k := by
  simp [history]

/-- A strategy chooses the next element after each history. Only the histories at the own times
matter.

Reference: Mycielski, *Games with perfect information*, in: Handbook of Game Theory 1 (1992),
§2. -/
abbrev Strategy (P : Type*) := List P → P

variable {T : Set ℕ} {X : Set (ℕ → P)} {s a b : Strategy P} {p q : ℕ → P}

/-- At the times in `T`, the sequence `p` follows the strategy `s`. -/
def Follows (T : Set ℕ) (s : Strategy P) (p : ℕ → P) : Prop := ∀ n ∈ T, p n = s (history p n)

/-- The player who moves at the times in `T` has a strategy that always leads to `X`.

Reference: Mycielski, *Games with perfect information*, in: Handbook of Game Theory 1 (1992),
§2. -/
def CanForce (T : Set ℕ) (X : Set (ℕ → P)) : Prop := ∃ s, ∀ p, Follows T s p → p ∈ X

section Play

open Classical in
/-- The histories if the players use the strategies `a` and `b`. -/
noncomputable def playHistory (T : Set ℕ) (a b : Strategy P) : ℕ → List P
  | 0 => []
  | n + 1 => playHistory T a b n ++
      [if n ∈ T then a (playHistory T a b n) else b (playHistory T a b n)]

open Classical in
/-- The outcome if the first player uses the strategy `a` and the second player uses `b`. -/
noncomputable def play (T : Set ℕ) (a b : Strategy P) (n : ℕ) : P :=
  if n ∈ T then a (playHistory T a b n) else b (playHistory T a b n)

private theorem history_play (n : ℕ) : history (play T a b) n = playHistory T a b n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [history_succ, ih, playHistory, play]

/-- The outcome follows the strategy of the first player. -/
theorem follows_play_left : Follows T a (play T a b) := fun n hn => by
  rw [history_play, play, ite_eq_left hn]

/-- The outcome follows the strategy of the second player. -/
theorem follows_play_right : Follows Tᶜ b (play T a b) := fun n hn => by
  rw [history_play, play, ite_eq_right hn]

/-- Two strategies determine the outcome. -/
theorem eq_play (ha : Follows T a p) (hb : Follows Tᶜ b p) : p = play T a b := by
  have h (n : ℕ) : history p n = history (play T a b) n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [history_succ, history_succ, ih]
      by_cases hn : n ∈ T
      · rw [ha n hn, follows_play_left n hn, ih]
      · rw [hb n hn, follows_play_right n hn, ih]
  exact funext fun n => history_eq_iff.mp (h (n + 1)) n n.lt_succ_self

/-- Each sequence that follows a strategy is the outcome for some strategy of the other player. -/
theorem exists_eq_play_left (ha : Follows T a p) : ∃ b, p = play T a b :=
  ⟨fun h => p h.length, eq_play ha fun n _ => by simp⟩

/-- Each sequence that follows a strategy is the outcome for some strategy of the other player. -/
theorem exists_eq_play_right (hb : Follows Tᶜ b p) : ∃ a, p = play T a b :=
  ⟨fun h => p h.length, eq_play (fun n _ => by simp) hb⟩

/-- At most one player can always win. -/
theorem CanForce.not_canForce_compl (h : CanForce T X) : ¬ CanForce Tᶜ Xᶜ := by
  rintro ⟨b, hb⟩
  obtain ⟨a, ha⟩ := h
  exact hb _ (follows_play_right (a := a)) (ha _ follows_play_left)

end Play

section GaleStewart

/-- The player who moves at the times in `T` can force `X` after the history `h`. -/
private def CanForceFrom (T : Set ℕ) (X : Set (ℕ → P)) (h : List P) : Prop :=
  ∃ s : Strategy P, ∀ p, history p h.length = h →
    (∀ n ∈ T, h.length ≤ n → p n = s (history p n)) → p ∈ X

private theorem canForceFrom_nil (h : CanForceFrom T X []) : CanForce T X :=
  h.imp fun _ hs p hp => hs p rfl fun n hn _ => hp n hn

private theorem history_append {h : List P} {x : P} (hp : history p h.length = h)
    (hx : p h.length = x) : history p (h ++ [x]).length = h ++ [x] := by
  rw [List.length_append, List.length_singleton, history_succ, hp, hx]

/-- If a player moves and has a good choice, then the position is good. -/
private theorem canForceFrom_of_exists {h : List P} (hT : h.length ∈ T) {x : P}
    (hx : CanForceFrom T X (h ++ [x])) : CanForceFrom T X h := by
  classical
  obtain ⟨s, hs⟩ := hx
  refine ⟨Function.update s h x, fun p hp hf => hs p (history_append hp ?_) fun n hn hle => ?_⟩
  · rw [hf _ hT le_rfl, hp, Function.update_self]
  · rw [List.length_append, List.length_singleton] at hle
    rw [hf n hn (by omega), Function.update_of_ne]
    intro h'
    have := congrArg List.length h'
    rw [length_history] at this
    omega

/-- If all choices are good, then the position is good, no matter who moves. -/
private theorem canForceFrom_of_forall [Nonempty P] {h : List P}
    (hx : ∀ x, CanForceFrom T X (h ++ [x])) : CanForceFrom T X h := by
  choose s hs using hx
  refine ⟨fun g => if hg : h.length < g.length then s g[h.length] g else Classical.arbitrary P,
    fun p hp hf => hs (p h.length) p (history_append hp rfl) fun n hn hle => ?_⟩
  rw [List.length_append, List.length_singleton] at hle
  have hle' : h.length < (history p n).length := by simpa using hle
  refine (hf n hn (by omega)).trans ((dite_eq_left hle').trans ?_)
  simp [history]

/-- **Games with a closed target are determined.** If the second player cannot always win, then the
first player can always move such that this stays true. In the end, the sequence is a limit of
sequences in the target.

Reference: Mycielski, *Games with perfect information*, in: Handbook of Game Theory 1 (1992),
Proposition 3.2, after Gale & Stewart (1953). -/
theorem canForce_or_of_isClosed [Nonempty P] [TopologicalSpace P] [DiscreteTopology P]
    (hX : IsClosed X) : CanForce T X ∨ CanForce Tᶜ Xᶜ := by
  classical
  by_contra! hc
  obtain ⟨h₁, h₂⟩ := hc
  let L (h : List P) : Prop := ¬ CanForceFrom Tᶜ Xᶜ h
  let s : Strategy P := fun h =>
    if hx : ∃ x, L (h ++ [x]) then hx.choose else Classical.arbitrary P
  refine h₁ ⟨s, fun p hp => ?_⟩
  have hL (n : ℕ) : L (history p n) := by
    induction n with
    | zero => exact fun h => h₂ (canForceFrom_nil h)
    | succ n ih =>
      rw [history_succ]
      by_cases hn : n ∈ T
      · have hx : ∃ x, L (history p n ++ [x]) := by
          by_contra! hx
          exact ih (canForceFrom_of_forall fun x => not_not.mp (hx x))
        rw [hp n hn]
        simp only [s, dite_eq_left hx]
        exact hx.choose_spec
      · exact fun h => ih (canForceFrom_of_exists (by simpa using hn) h)
  by_contra hpX
  obtain ⟨_, ⟨q, n, rfl⟩, hpq, hsub⟩ :=
    (PiNat.isTopologicalBasis_cylinders fun _ => P).exists_subset_of_mem_open hpX hX.isOpen_compl
  refine hL n ⟨fun _ => Classical.arbitrary P, fun r hr _ => hsub fun k hk => ?_⟩
  rw [length_history, history_eq_iff] at hr
  exact (hr k hk).trans (hpq k hk)

/-- **Games with an open target are determined.**

Reference: Mycielski, *Games with perfect information*, in: Handbook of Game Theory 1 (1992),
Proposition 3.2, after Gale & Stewart (1953). -/
theorem canForce_or_of_isOpen [Nonempty P] [TopologicalSpace P] [DiscreteTopology P]
    (hX : IsOpen X) : CanForce T X ∨ CanForce Tᶜ Xᶜ := by
  simpa using (canForce_or_of_isClosed (T := Tᶜ) hX.isClosed_compl).symm

end GaleStewart

section Countable

/-- **A countable set can be avoided** by a player who moves infinitely often and has at least two
choices. At the move number `k`, the player chooses something else than the sequence number `k`.

Reference: Mycielski, *Games with perfect information*, in: Handbook of Game Theory 1 (1992), §4,
for a game in which the other player has more freedom. -/
theorem canForce_compl_of_countable [Nontrivial P] (hT : T.Infinite) (hX : X.Countable) :
    CanForce T Xᶜ := by
  classical
  rcases X.eq_empty_or_nonempty with rfl | hne
  · exact ⟨fun _ => Classical.arbitrary P, fun _ _ => id⟩
  obtain ⟨e, rfl⟩ := hX.exists_eq_range hne
  choose other hother using fun x : P => exists_ne x
  refine ⟨fun h => other (e (Nat.count (· ∈ T) h.length) h.length), ?_⟩
  rintro _ hp ⟨k, rfl⟩
  have h := hp _ (Nat.nth_mem_of_infinite (p := (· ∈ T)) hT k)
  simp only [length_history, Nat.count_nth_of_infinite (p := (· ∈ T)) hT] at h
  exact hother _ h.symm

end Countable

section Value

variable {α : Type*} [CompleteLinearOrder α] {f : (ℕ → P) → α} {x : α}

/-- The first player can guarantee the payoff `x`. -/
theorem canForce_iff_exists_forall_play :
    CanForce T X ↔ ∃ a, ∀ b, play T a b ∈ X :=
  exists_congr fun _ => ⟨fun h _ => h _ follows_play_left, fun h _ hp => by
    obtain ⟨b, rfl⟩ := exists_eq_play_left hp
    exact h b⟩

/-- The second player can keep the outcome out of the target. -/
theorem canForce_compl_iff_exists_forall_play :
    CanForce Tᶜ Xᶜ ↔ ∃ b, ∀ a, play T a b ∉ X :=
  exists_congr fun _ => ⟨fun h _ => h _ follows_play_right, fun h _ hp => by
    obtain ⟨a, rfl⟩ := exists_eq_play_right hp
    exact h a⟩

/-- **Games with a payoff have a value** if, for each level `x`, the outcomes with a payoff below
`x` or the outcomes with a payoff of at most `x` form an open or a closed set. Semicontinuous
payoffs satisfy this. The payoffs can be real numbers with `±∞`.

Reference: Mycielski, *Games with perfect information*, in: Handbook of Game Theory 1 (1992),
Corollary 3.3, after Gale & Stewart (1953). -/
theorem iSup_iInf_play_eq [Nonempty P] [TopologicalSpace P] [DiscreteTopology P] [DenselyOrdered α]
    (hf : ∀ x, IsOpen {p | f p < x} ∨ IsClosed {p | f p < x} ∨
      IsOpen {p | f p ≤ x} ∨ IsClosed {p | f p ≤ x}) :
    ⨆ a, ⨅ b, f (play T a b) = ⨅ b, ⨆ a, f (play T a b) := by
  refine le_antisymm (iSup_iInf_le_iInf_iSup _) (not_lt.mp fun hlt => ?_)
  obtain ⟨x, h₁, h₂⟩ := exists_between hlt
  -- The second player tries to stay below the level `x`.
  obtain ⟨S, hS, hle, hge⟩ : ∃ S : Set (ℕ → P), (CanForce T Sᶜ ∨ CanForce Tᶜ Sᶜᶜ) ∧
      (∀ p ∈ S, f p ≤ x) ∧ ∀ p ∉ S, x ≤ f p := by
    rcases hf x with h | h | h | h
    · exact ⟨_, canForce_or_of_isClosed h.isClosed_compl, fun p hp => le_of_lt hp,
        fun p hp => not_lt.mp hp⟩
    · exact ⟨_, canForce_or_of_isOpen h.isOpen_compl, fun p hp => le_of_lt hp,
        fun p hp => not_lt.mp hp⟩
    · exact ⟨_, canForce_or_of_isClosed h.isClosed_compl, fun p hp => hp,
        fun p hp => (not_le.mp hp).le⟩
    · exact ⟨_, canForce_or_of_isOpen h.isOpen_compl, fun p hp => hp,
        fun p hp => (not_le.mp hp).le⟩
  rcases hS with ⟨a, ha⟩ | ⟨b, hb⟩
  · exact h₁.not_ge (le_iSup_of_le a (le_iInf fun b => hge _ (ha _ follows_play_left)))
  · exact h₂.not_ge (iInf_le_of_le b (iSup_le fun a =>
      hle _ (not_not.mp (hb _ follows_play_right))))

/-- **Finite games have a value.** Here the payoff only depends on the first `n` choices, but the
set of choices can be infinite.

Reference: Mycielski, *Games with perfect information*, in: Handbook of Game Theory 1 (1992),
Proposition 2.1, after Zermelo (1913). -/
theorem iSup_iInf_play_eq_of_finite [Nonempty P] [DenselyOrdered α] {n : ℕ}
    (hf : ∀ p q : ℕ → P, (∀ k < n, p k = q k) → f p = f q) :
    ⨆ a, ⨅ b, f (play T a b) = ⨅ b, ⨆ a, f (play T a b) := by
  let : TopologicalSpace P := ⊥
  have : DiscreteTopology P := ⟨rfl⟩
  refine iSup_iInf_play_eq fun x => .inl ?_
  refine (PiNat.isTopologicalBasis_cylinders fun _ => P).isOpen_iff.mpr fun p hp =>
    ⟨_, ⟨p, n, rfl⟩, PiNat.self_mem_cylinder p n, fun q hq => ?_⟩
  exact (hf q p hq).trans_lt hp

end Value

end

end GameTheoryLib.InfiniteGame
