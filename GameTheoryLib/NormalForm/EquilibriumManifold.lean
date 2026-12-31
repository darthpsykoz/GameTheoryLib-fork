module

public import GameTheoryLib.MathlibExtras.SimplexProjection
public import GameTheoryLib.NormalForm.MixedStrategy
public import Mathlib.Geometry.Convex.ConvexSpace.Topology
public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.Topology.Semicontinuity.Hemicontinuity

import Mathlib.Analysis.Convex.Contractible
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Maps.Proper.Basic

/-!
# The equilibrium manifold

Fix finitely many players and finite action sets. A game is then a payoff function. The equilibrium
manifold is the set of all pairs of a payoff function and a mixed Nash equilibrium for it.

This set is closed. So a limit of equilibria is an equilibrium of the limit game, and the set of
equilibria is upper hemicontinuous. By the theorem of Kohlberg and Mertens, the equilibrium manifold
is homeomorphic to the space of all payoff functions, which is a Euclidean space.

The homeomorphism uses two facts. First, adding to the payoff of a player a function of their own
action moves the payoff of each action, against every mixed profile, by exactly this function.
Second, a mixed strategy is a best reply if and only if it is the projection onto the simplex of
itself plus the vector of the payoffs of the actions.
-/

namespace GameTheoryLib

public section

open Convexity Filter MathlibExtras Topology

namespace StrategicGame

variable {N : Type*} {A : N → Type*}

/-- The game with the action sets `A` and the payoff function `u`. -/
abbrev ofPayoffFun (u : (∀ i, A i) → N → ℝ) : StrategicGame N ℝ where
  strategy := A
  payoff := u

variable [Fintype N] [DecidableEq N]

variable (A) in
/-- All pairs of a payoff function and a mixed Nash equilibrium of the game with these payoffs.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), Definition 5.70. -/
@[expose]
def equilibriumManifold : Set (((∀ i, A i) → N → ℝ) × ∀ i, MixedStrategy (A i)) :=
  {p | (ofPayoffFun p.1).mixedExtension.IsNashEquilibrium p.2}

theorem mem_equilibriumManifold {u : (∀ i, A i) → N → ℝ} {σ : ∀ i, MixedStrategy (A i)} :
    (u, σ) ∈ equilibriumManifold A ↔ (ofPayoffFun u).mixedExtension.IsNashEquilibrium σ :=
  Iff.rfl

/-- The expected payoff is continuous in the payoff function and the mixed profile together. -/
theorem continuous_expectedPayoff_ofPayoffFun [∀ i, Finite (A i)] (i : N) :
    Continuous fun p : ((∀ i, A i) → N → ℝ) × (∀ i, MixedStrategy (A i)) =>
      (ofPayoffFun p.1).expectedPayoff p.2 i := by
  let (j : N) := Fintype.ofFinite (A j)
  have h (p : ((∀ i, A i) → N → ℝ) × (∀ i, MixedStrategy (A i))) :=
    (ofPayoffFun p.1).expectedPayoff_eq_sum p.2 i
  have hc : Continuous fun p : ((∀ i, A i) → N → ℝ) × (∀ i, MixedStrategy (A i)) =>
      ∑ a : ∀ i, A i, (∏ j, (p.2 j).weights (a j)) * p.1 a i := by
    fun_prop
  exact hc.congr fun p => (h p).symm

private theorem continuous_expectedPayoff_deviate [∀ i, Finite (A i)] (i : N)
    (q : MixedStrategy (A i)) :
    Continuous fun p : ((∀ i, A i) → N → ℝ) × (∀ i, MixedStrategy (A i)) =>
      (ofPayoffFun p.1).expectedPayoff (Function.update p.2 i q) i :=
  (continuous_expectedPayoff_ofPayoffFun i).comp
    (continuous_fst.prodMk (continuous_snd.update i continuous_const))

/-- The equilibrium manifold is closed. -/
theorem isClosed_equilibriumManifold [∀ i, Finite (A i)] : IsClosed (equilibriumManifold A) := by
  have : equilibriumManifold A = ⋂ i, ⋂ q : MixedStrategy (A i),
      {p | (ofPayoffFun p.1).expectedPayoff (Function.update p.2 i q) i ≤
        (ofPayoffFun p.1).expectedPayoff p.2 i} := by
    ext p
    simp only [Set.mem_iInter]
    rfl
  rw [this]
  exact isClosed_iInter fun i => isClosed_iInter fun q =>
    isClosed_le (continuous_expectedPayoff_deviate i q) (continuous_expectedPayoff_ofPayoffFun i)

/-- A limit of Nash equilibria is a Nash equilibrium of the limit game.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), Exercise 5.86. -/
theorem isNashEquilibrium_of_tendsto [∀ i, Finite (A i)] {ι : Type*} {l : Filter ι} [l.NeBot]
    {u : ι → (∀ i, A i) → N → ℝ} {σ : ι → ∀ i, MixedStrategy (A i)}
    {u' : (∀ i, A i) → N → ℝ} {σ' : ∀ i, MixedStrategy (A i)}
    (hu : Tendsto u l (𝓝 u')) (hσ : Tendsto σ l (𝓝 σ'))
    (h : ∀ᶠ k in l, (ofPayoffFun (u k)).mixedExtension.IsNashEquilibrium (σ k)) :
    (ofPayoffFun u').mixedExtension.IsNashEquilibrium σ' := by
  have h' : ∀ᶠ k in l, (u k, σ k) ∈ equilibriumManifold A := h
  have hlim := hu.prodMk_nhds hσ
  exact mem_equilibriumManifold.mp (isClosed_equilibriumManifold.mem_of_tendsto hlim h')

/-- The set of mixed Nash equilibria is upper hemicontinuous in the payoffs: if the payoffs change
a little, then every equilibrium of the new game is close to some equilibrium of the old game. -/
theorem upperHemicontinuous_isNashEquilibrium [∀ i, Finite (A i)] :
    UpperHemicontinuous fun u : (∀ i, A i) → N → ℝ =>
      {σ : ∀ i, MixedStrategy (A i) | (ofPayoffFun u).mixedExtension.IsNashEquilibrium σ} := by
  refine upperHemicontinuous_iff_isClosed_compl_preimage_Iic_compl.mpr fun C hC => ?_
  have h := isClosedMap_fst_of_compactSpace _
    ((isClosed_equilibriumManifold (A := A)).inter (hC.preimage continuous_snd))
  convert h using 1
  ext u
  simp only [Set.mem_compl_iff, Set.mem_preimage, Set.mem_Iic, Set.not_subset, Set.mem_image,
    Set.mem_inter_iff, Prod.exists, exists_and_right, exists_eq_right, not_not]
  rfl

section Shift

variable [∀ i, Fintype (A i)]

/-- The payoff of the action `b` to player `i`, averaged over all actions of the others. -/
private noncomputable def average (u : (∀ i, A i) → N → ℝ) (i : N) (b : A i) : ℝ :=
  (∏ j, (Fintype.card (A j) : ℝ)⁻¹) * ∑ a, u (Function.update a i b) i

/-- The number that the homeomorphism adds to the payoff of player `i` at profiles with their
action `b`. -/
private noncomputable def shift (u : (∀ i, A i) → N → ℝ) (σ : ∀ i, MixedStrategy (A i)) (i : N)
    (b : A i) : ℝ :=
  (σ i).weights b + (ofPayoffFun u).expectedPayoff (Function.update σ i (.single b)) i -
    average u i b

private theorem average_add [∀ i, Nonempty (A i)] (u : (∀ i, A i) → N → ℝ) (g : ∀ i, A i → ℝ)
    (i : N) (b : A i) :
    average (fun a i => u a i + g i (a i)) i b = average u i b + g i b := by
  have h : (∏ j, (Fintype.card (A j) : ℝ)⁻¹) * ∏ j, (Fintype.card (A j) : ℝ) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun j _ => inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  simp only [average, Function.update_self, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_pi, nsmul_eq_mul, Nat.cast_prod, mul_add]
  rw [← mul_assoc, h, one_mul]

omit [∀ i, Fintype (A i)] in
private theorem expectedPayoff_add [∀ i, Finite (A i)] (u : (∀ i, A i) → N → ℝ) (g : ∀ i, A i → ℝ)
    (σ : ∀ i, MixedStrategy (A i)) (i : N) (b : A i) :
    (ofPayoffFun fun a i => u a i + g i (a i)).expectedPayoff (Function.update σ i (.single b)) i =
      (ofPayoffFun u).expectedPayoff (Function.update σ i (.single b)) i + g i b := by
  let (j : N) := Fintype.ofFinite (A j)
  let τ := Function.update σ i (.single b)
  have h₁ : ∑ a : ∀ j, A j, ∏ j, (τ j).weights (a j) = 1 := by
    rw [← Fintype.prod_sum]
    exact Finset.prod_eq_one fun j _ => (τ j).total_of_fintype
  have h₂ : ∀ a : ∀ j, A j, (∏ j, (τ j).weights (a j)) * g i (a i) =
      (∏ j, (τ j).weights (a j)) * g i b := fun a => by
    by_cases ha : a i = b
    · rw [ha]
    · rw [Finset.prod_eq_zero (Finset.mem_univ i), zero_mul, zero_mul]
      simp [τ, Ne.symm ha]
  refine ((ofPayoffFun fun a i => u a i + g i (a i)).expectedPayoff_eq_sum τ i).trans ?_
  refine Eq.trans ?_ (congrArg (· + g i b) ((ofPayoffFun u).expectedPayoff_eq_sum τ i).symm)
  simp only [mul_add, Finset.sum_add_distrib, h₂, ← Finset.sum_mul, h₁, one_mul]

private theorem shift_add [∀ i, Nonempty (A i)] (u : (∀ i, A i) → N → ℝ) (g : ∀ i, A i → ℝ)
    (σ : ∀ i, MixedStrategy (A i)) : shift (fun a i => u a i + g i (a i)) σ = shift u σ := by
  funext i b
  have h := expectedPayoff_add u g σ i b
  simp only [shift, average_add]
  rw [h]
  ring

private theorem continuous_average (i : N) (b : A i) :
    Continuous fun u : (∀ i, A i) → N → ℝ => average u i b := by
  unfold average
  fun_prop

private theorem continuous_shift (i : N) (b : A i) :
    Continuous fun p : ((∀ i, A i) → N → ℝ) × (∀ i, MixedStrategy (A i)) => shift p.1 p.2 i b := by
  have h₁ := (continuous_average i b).comp (continuous_fst (Y := ∀ i, MixedStrategy (A i)))
  have h₂ := continuous_expectedPayoff_deviate i (.single b : MixedStrategy (A i))
  have h₃ : Continuous fun p : ((∀ i, A i) → N → ℝ) × (∀ i, MixedStrategy (A i)) =>
      (p.2 i).weights b := by fun_prop
  exact (h₃.add h₂).sub h₁

end Shift

/-- A mixed profile is a Nash equilibrium if and only if the strategy of every player is the
projection onto the simplex of itself plus the vector of the payoffs of the actions.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), §5.10. -/
theorem isNashEquilibrium_mixedExtension_iff_simplexProjection {G : StrategicGame N ℝ}
    [∀ i, Fintype (G.strategy i)] [∀ i, Nonempty (G.strategy i)] {σ : G.mixedExtension.Profile} :
    G.mixedExtension.IsNashEquilibrium σ ↔ ∀ i, simplexProjection (fun b =>
      (σ i).weights b + G.expectedPayoff (deviate σ i (.single b)) i) = σ i := by
  refine forall_congr' fun i => ?_
  rw [simplexProjection_eq_iff]
  refine forall_congr' fun q => ?_
  have h (q : MixedStrategy (G.strategy i)) := (G.expectedPayoff_update σ i q).trans
    (iConvexComb_eq_univ_sum _ _)
  have hσ := h (σ i)
  rw [deviate_eq_self] at hσ
  change G.expectedPayoff (deviate σ i q) i ≤ G.expectedPayoff σ i ↔ _
  rw [h q, hσ, ← sub_nonpos, ← Finset.sum_sub_distrib]
  refine iff_of_eq (congrArg (· ≤ 0) (Finset.sum_congr rfl fun b _ => ?_))
  ring

variable (A) in
/-- **The theorem of Kohlberg and Mertens.** The equilibrium manifold is homeomorphic to the space
of all payoff functions.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), Theorem 5.71. -/
theorem nonempty_equilibriumManifold_homeomorph [∀ i, Finite (A i)] [∀ i, Nonempty (A i)] :
    Nonempty (equilibriumManifold A ≃ₜ ((∀ i, A i) → N → ℝ)) := by
  let (i : N) := Fintype.ofFinite (A i)
  let s (v : (∀ i, A i) → N → ℝ) (i : N) : MixedStrategy (A i) := simplexProjection (average v i)
  let f (p : ((∀ i, A i) → N → ℝ) × (∀ i, MixedStrategy (A i))) : (∀ i, A i) → N → ℝ :=
    fun a i => p.1 a i + shift p.1 p.2 i (a i)
  let g (v : (∀ i, A i) → N → ℝ) : (∀ i, A i) → N → ℝ :=
    fun a i => v a i + -shift v (s v) i (a i)
  have hs : Continuous s := continuous_pi fun i =>
    continuous_simplexProjection.comp (continuous_pi fun b => continuous_average i b)
  have hf : Continuous f := continuous_pi fun a => continuous_pi fun i =>
    (by fun_prop : Continuous fun p : ((∀ i, A i) → N → ℝ) × (∀ i, MixedStrategy (A i)) =>
      p.1 a i).add (continuous_shift i (a i))
  have hg : Continuous g := continuous_pi fun a => continuous_pi fun i =>
    (by fun_prop : Continuous fun v : (∀ i, A i) → N → ℝ => v a i).add
      ((continuous_shift i (a i)).comp (continuous_id.prodMk hs)).neg
  have hiff (u : (∀ i, A i) → N → ℝ) (σ : ∀ i, MixedStrategy (A i)) :
      (u, σ) ∈ equilibriumManifold A ↔ s (f (u, σ)) = σ := by
    rw [mem_equilibriumManifold, isNashEquilibrium_mixedExtension_iff_simplexProjection,
      funext_iff]
    refine forall_congr' fun i => ?_
    have : average (f (u, σ)) i = fun b => (σ i).weights b +
        (ofPayoffFun u).expectedPayoff (Function.update σ i (.single b)) i := by
      funext b
      refine (average_add u (shift u σ) i b).trans ?_
      simp only [shift]
      ring
    exact iff_of_eq (congrArg (fun x => simplexProjection x = σ i) this.symm)
  have hfg (v : (∀ i, A i) → N → ℝ) : f (g v, s v) = v := by
    funext a i
    have : shift (g v) (s v) = shift v (s v) := shift_add v (fun i b => -shift v (s v) i b) (s v)
    simp only [f, this, g]
    ring
  exact ⟨{
    toFun p := f p.1
    invFun v := ⟨(g v, s v), (hiff _ _).mpr (congrArg s (hfg v))⟩
    left_inv := by
      rintro ⟨⟨u, σ⟩, hp⟩
      have hσ := (hiff u σ).mp hp
      refine Subtype.ext (Prod.ext ?_ hσ)
      funext a i
      have : shift (f (u, σ)) σ = shift u σ := shift_add u (shift u σ) σ
      change f (u, σ) a i + -shift (f (u, σ)) (s (f (u, σ))) i (a i) = u a i
      rw [hσ, this]
      simp only [f]
      ring
    right_inv := hfg
    continuous_toFun := hf.comp continuous_subtype_val
    continuous_invFun := (hg.prodMk hs).subtype_mk _ }⟩

/-- The equilibrium manifold is contractible. In particular, a continuous path of games and
equilibria connects every equilibrium of a game to every equilibrium of every other game. -/
theorem contractibleSpace_equilibriumManifold [∀ i, Finite (A i)] [∀ i, Nonempty (A i)] :
    ContractibleSpace (equilibriumManifold A) :=
  let ⟨e⟩ := nonempty_equilibriumManifold_homeomorph A
  e.contractibleSpace

end StrategicGame

end

end GameTheoryLib
