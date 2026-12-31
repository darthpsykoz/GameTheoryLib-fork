module

public import GameTheoryLib.NormalForm.BetterReplySecure
public import Mathlib.Analysis.Convex.Quasiconvex
public import Mathlib.Topology.Algebra.Module.Basic

import GameTheoryLib.MathlibExtras.StdSimplex
import GameTheoryLib.NormalForm.Existence
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.IsUniformGroup.Defs
import Mathlib.Topology.Separation.CompletelyRegular
import Mathlib.Topology.UniformSpace.Uniformizable
import Mathlib.Topology.MetricSpace.Sequences

/-!
# Pure equilibria without continuous payoffs

Let all action sets be compact and convex, let the payoffs be bounded, and let the payoff of each
player be quasi-concave in the own action. If the game is better-reply secure, then it has a pure
Nash equilibrium. This is Reny's theorem (`exists_isNashEquilibrium_of_isBetterReplySecure`). For
continuous payoffs, it gives the theorem of Debreu, Fan and Glicksberg
(`exists_isNashEquilibrium_of_quasiconcaveOn`).

**The proof.** Suppose that there is no equilibrium. Then around each profile there is a box in
which each player `i` can secure some amount `α i` with one action, but in which somebody always
gets less than `α i`. Finitely many smaller boxes are enough. Now let each player choose weights on
these finitely many actions. An action is worth `α i` if the others are in the small box, and less
if they leave the larger box. These values are continuous, so there is an equilibrium of this new
game. There, each player uses only actions that secure at least the `α i` of a box that contains the
profile. The payoffs are quasi-concave, so nobody gets less than `α i`. This is a contradiction.
-/

namespace GameTheoryLib.ConstrainedGame

public section

open Filter Function Set Topology

variable {N : Type*} [DecidableEq N] {E : N → Type*} [∀ i, TopologicalSpace (E i)]
  {G : ConstrainedGame N E ℝ}

/-- Around a profile that is not an equilibrium, one vector `α` separates what the players get from
what they can secure. -/
private theorem exists_secured [Finite N] {M : ℝ} (hM : ∀ x ∈ univ.pi G.actions, ∀ i,
      |G.payoff x i| ≤ M) (hG : G.IsBetterReplySecure) {x : ∀ i, E i} (hx : x ∈ univ.pi G.actions)
    (hne : ∃ i, ∃ a ∈ G.actions i, G.payoff x i < G.ownPayoff x i a) :
    ∃ α : N → ℝ, (∀ i, -(M + 1) ≤ α i) ∧ (∀ i, ∃ a ∈ G.actions i, G.Secures x i a (α i)) ∧
      ∀ᶠ y in 𝓝[univ.pi G.actions] x, ∃ i, G.payoff y i < α i := by
  let S (i : N) : Set ℝ := {α | ∃ a ∈ G.actions i, G.Secures x i a α}
  have hS (i : N) : -M ∈ S i := ⟨x i, hx i (mem_univ i), eventually_mem_nhdsWithin.mono fun y hy =>
    (abs_le.1 (hM _ (update_mem_pi hy (hx i (mem_univ i))) i)).1⟩
  have hSM (i : N) : BddAbove (S i) := by
    refine ⟨M, fun α ⟨a, ha, h⟩ => ?_⟩
    have := h.self_of_nhdsWithin hx
    exact this.trans (abs_le.1 (hM _ (update_mem_pi hx ha) i)).2
  let s (i : N) : ℝ := sSup (S i)
  -- For a small error, somebody gets less near `x`.
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ∀ᶠ y in 𝓝[univ.pi G.actions] x,
      ∃ i, G.payoff y i < s i - 1 / ((n : ℝ) + 1) := by
    by_contra h
    push Not at h
    let K : Set (N → ℝ) := univ.pi fun _ => Icc (-M) M
    have hK : IsCompact K := isCompact_univ_pi fun _ => isCompact_Icc
    have hlim (n : ℕ) : ∃ v ∈ K, (∀ i, s i - 1 / ((n : ℝ) + 1) ≤ v i) ∧
        (x, v) ∈ closure ((fun y => (y, G.payoff y)) '' univ.pi G.actions) := by
      let P : Set (∀ i, E i) := {y | ∀ i, s i - 1 / ((n : ℝ) + 1) ≤ G.payoff y i}
      have : (𝓝[univ.pi G.actions] x ⊓ 𝓟 P).NeBot := frequently_mem_iff_neBot.1 (h n)
      let u := Ultrafilter.of (𝓝[univ.pi G.actions] x ⊓ 𝓟 P)
      have hu : (u : Filter _) ≤ 𝓝[univ.pi G.actions] x ⊓ 𝓟 P := Ultrafilter.of_le _
      have hu₁ : ∀ᶠ y in u, y ∈ univ.pi G.actions :=
        (hu.trans inf_le_left) eventually_mem_nhdsWithin
      have hu₂ : ∀ᶠ y in u, y ∈ P := (hu.trans inf_le_right) (mem_principal_self P)
      have hu₃ : ∀ᶠ y in u, G.payoff y ∈ K := hu₁.mono fun y hy i _ => abs_le.1 (hM y hy i)
      obtain ⟨v, hv, huv⟩ := hK.ultrafilter_le_nhds (u.map G.payoff)
        (le_principal_iff.2 (Filter.mem_map.2 hu₃))
      have hpay : Tendsto G.payoff u (𝓝 v) := huv
      refine ⟨v, hv, fun i => ?_, ?_⟩
      · exact ge_of_tendsto (((continuous_apply i).tendsto v).comp hpay)
          (hu₂.mono fun y hy => hy i)
      · have hid : Tendsto id (u : Filter (∀ i, E i)) (𝓝 x) :=
          (hu.trans inf_le_left).trans nhdsWithin_le_nhds
        exact mem_closure_of_tendsto (hid.prodMk_nhds hpay)
          (hu₁.mono fun y hy => ⟨y, hy, rfl⟩)
    choose v hvK hv hvG using hlim
    obtain ⟨w, -, φ, hφ, hw⟩ := hK.tendsto_subseq hvK
    obtain ⟨i, a, ha, α, hα, hsec⟩ := hG x hx hne w
      (isClosed_closure.mem_of_tendsto (tendsto_const_nhds.prodMk_nhds hw)
        (Eventually.of_forall fun n => hvG (φ n)))
    have h₁ : s i ≤ w i := by
      have h₀ : Tendsto (fun n => s i - 1 / ((φ n : ℝ) + 1)) atTop (𝓝 (s i - 0)) :=
        tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop)
      rw [sub_zero] at h₀
      exact le_of_tendsto_of_tendsto' h₀ (((continuous_apply i).tendsto w).comp hw)
        fun n => hv (φ n) i
    exact absurd (le_csSup (hSM i) ⟨a, ha, hsec⟩) (not_le.2 (h₁.trans_lt hα))
  have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  have hle : 1 / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith [n.cast_nonneg (α := ℝ)])
    (by positivity)
  refine ⟨fun i => s i - 1 / ((n : ℝ) + 1), fun i => ?_, fun i => ?_, hn⟩
  · linarith [le_csSup (hSM i) (hS i)]
  · obtain ⟨β, ⟨a, ha, h⟩, hβ⟩ := exists_lt_of_lt_csSup ⟨_, hS i⟩
      (show s i - 1 / ((n : ℝ) + 1) < sSup (S i) from sub_lt_self _ hpos)
    exact ⟨a, ha, h.mono fun y hy => hβ.le.trans hy⟩

/-- A continuous function that is one near `x` and zero outside of a neighborhood of `x`. -/
private theorem exists_bump {X : Type*} [TopologicalSpace X] [CompletelyRegularSpace X] {x : X}
    {U : Set X} (hU : U ∈ 𝓝 x) : ∃ f : X → ℝ, Continuous f ∧ (∀ y, f y ∈ Icc (0 : ℝ) 1) ∧
      (∀ y ∉ U, f y = 0) ∧ ∃ V, IsOpen V ∧ x ∈ V ∧ ∀ y ∈ V, f y = 1 := by
  obtain ⟨W, hWU, hW, hxW⟩ := mem_nhds_iff.1 hU
  obtain ⟨g, hg, hgx, hgW⟩ := CompletelyRegularSpace.completely_regular x Wᶜ hW.isClosed_compl
    (not_not_intro hxW)
  have hg' : Continuous fun y => (g y : ℝ) := continuous_subtype_val.comp hg
  refine ⟨fun y => min 1 (2 * (1 - (g y : ℝ))), by fun_prop, fun y => ⟨le_min zero_le_one
    (by linarith [(g y).2.2]), min_le_left _ _⟩, fun y hy => ?_, {y | (g y : ℝ) < 1 / 2},
    isOpen_lt hg' continuous_const, by simp [hgx], fun y hy => ?_⟩
  · have : g y = 1 := hgW fun h => hy (hWU h)
    simp [this]
  · have : (g y : ℝ) < 1 / 2 := hy
    exact min_eq_left (by linarith)

/-- The points of player `i` if the weights `w` are put on the actions `a`. -/
private theorem sum_smul_mem {ι : Type*} [Fintype ι] {F : Type*} [AddCommGroup F] [Module ℝ F]
    {C : Set F} (hC : Convex ℝ C) {w : ι → ℝ} (hw₀ : ∀ k, 0 ≤ w k) (hw₁ : ∑ k, w k = 1) {a : ι → F}
    (ha : ∀ k, 0 < w k → a k ∈ C) : ∑ k, w k • a k ∈ C := by
  classical
  have h (k : ι) : k ∉ Finset.univ.filter (fun k => 0 < w k) → w k = 0 := fun hk =>
    le_antisymm (not_lt.1 fun h => hk (by simpa using h)) (hw₀ k)
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun k => 0 < w k))
    fun k _ hk => by rw [h k hk, zero_smul]]
  refine hC.sum_mem (fun k _ => hw₀ k) ?_ fun k hk => ha k (Finset.mem_filter.1 hk).2
  rw [← hw₁]
  exact Finset.sum_subset (Finset.subset_univ _) fun k _ hk => h k hk

variable [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)] [∀ i, IsTopologicalAddGroup (E i)]
  [∀ i, ContinuousSMul ℝ (E i)]

/-- An equilibrium of the game in which the players choose weights on finitely many actions `a k`.
The value of `a k i` for player `i` is `g k i`, which does not depend on the own action. -/
private theorem exists_weights [Finite N] {ι : Type*} [Fintype ι] [Nonempty ι]
    {g : ι → N → (∀ i, E i) → ℝ} (hg : ∀ k i, Continuous (g k i))
    (hown : ∀ k i x b, g k i (update x i b) = g k i x) (a : ι → ∀ i, E i) :
    ∃ w : N → ι → ℝ, (∀ i k, 0 ≤ w i k) ∧ (∀ i, ∑ k, w i k = 1) ∧
      ∀ i k, g k i (fun j => ∑ l, w j l • a l j) ≤
        ∑ l, w i l * g l i (fun j => ∑ l, w j l • a l j) := by
  classical
  let C : Set (ι → ℝ) := range fun p : Convexity.StdSimplex ℝ ι => ⇑p.weights
  have hCmem {w : ι → ℝ} : w ∈ C ↔ (∀ k, 0 ≤ w k) ∧ ∑ k, w k = 1 := by
    rw [show C = _ from Convexity.StdSimplex.range_toFun_comp_weights ..]
    simp [mem_iInter]
  let H : ConstrainedGame N (fun _ => ι → ℝ) ℝ :=
    { actions := fun _ => C
      payoff := fun w i => ∑ l, w i l * g l i (fun j => ∑ l, w j l • a l j) }
  have hz (w : N → ι → ℝ) (i : N) (b : ι → ℝ) (l : ι) :
      g l i (fun j => ∑ l, update w i b j l • a l j) = g l i fun j => ∑ l, w j l • a l j := by
    have : (fun j => ∑ l, update w i b j l • a l j) =
        update (fun j => ∑ l, w j l • a l j) i (∑ l, b l • a l i) := by
      funext j
      rcases eq_or_ne j i with rfl | hj
      · simp
      · simp [hj]
    rw [this, hown]
  have hown' (w : N → ι → ℝ) (i : N) (b : ι → ℝ) : H.ownPayoff w i b =
      ∑ l, b l * g l i (fun j => ∑ l, w j l • a l j) := by
    simp only [ownPayoff, H, hz, update_self]
  have hsingle (k : ι) : Pi.single k (1 : ℝ) ∈ C := hCmem.2
    ⟨fun l => (Pi.single_nonneg.2 zero_le_one : (0 : ι → ℝ) ≤ Pi.single k 1) l, by simp⟩
  obtain ⟨σ, hσ⟩ := H.exists_isNashEquilibrium_of_concaveOn
    (fun _ => ⟨_, hsingle (Classical.arbitrary ι)⟩)
    (fun _ => isCompact_range
      (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ _).continuous)
    (fun i => Continuous.continuousOn (by
      dsimp only [H]
      refine continuous_finsetSum _ fun l _ => .mul (by fun_prop) ((hg l i).comp ?_)
      fun_prop))
    fun x _ i => ⟨MathlibExtras.convex_range_weights _, fun y _ z _ p q _ _ _ => by
      rw [hown', hown', hown']
      simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib, Pi.add_apply,
        Pi.smul_apply]
      exact (Finset.sum_congr rfl fun l _ => by ring).le⟩
  refine ⟨fun i => (σ i).1, fun i => (hCmem.1 (σ i).2).1, fun i => (hCmem.1 (σ i).2).2,
    fun i k => ?_⟩
  have h := hσ i ⟨_, hsingle k⟩
  have hdev : (fun j => (StrategicGame.deviate (G := H.toStrategicGame) σ i
      ⟨_, hsingle k⟩ j).val) = update (fun j => (σ j).val) i (Pi.single k 1) := by
    ext1 j
    exact apply_update (fun j (y : H.actions j) => y.val) _ i _ j
  change H.payoff (fun j => (StrategicGame.deviate (G := H.toStrategicGame) σ i
    ⟨_, hsingle k⟩ j).val) i ≤ H.payoff (fun j => (σ j).val) i at h
  rw [hdev] at h
  change H.ownPayoff _ i _ ≤ _ at h
  rw [hown'] at h
  simpa [Pi.single_apply] using h

/-- Some feasible profile is an equilibrium. -/
private theorem exists_forall_ownPayoff_le [Finite N] (hne : ∀ i, (G.actions i).Nonempty)
    (hc : ∀ i, IsCompact (G.actions i)) {M : ℝ}
    (hM : ∀ x ∈ univ.pi G.actions, ∀ i, |G.payoff x i| ≤ M)
    (hq : ∀ x ∈ univ.pi G.actions, ∀ i, QuasiconcaveOn ℝ (G.actions i) (G.ownPayoff x i))
    (hG : G.IsBetterReplySecure) :
    ∃ x ∈ univ.pi G.actions, ∀ i, ∀ a ∈ G.actions i, G.ownPayoff x i a ≤ G.payoff x i := by
  let := Fintype.ofFinite N
  by_contra h
  push Not at h
  have (i : N) : CompletelyRegularSpace (E i) := by
    let := IsTopologicalAddGroup.rightUniformSpace (E i)
    infer_instance
  have hv (i : N) : Convex ℝ (G.actions i) := by
    obtain ⟨x, hx⟩ := univ_pi_nonempty_iff.2 hne
    exact (hq x hx i).convex
  -- The boxes, and what each player can secure there.
  have hbox (x : univ.pi G.actions) : ∃ (α : N → ℝ) (a : ∀ i, E i) (f : ∀ i, E i → ℝ)
      (V : ∀ i, Set (E i)), (∀ i, -(M + 1) ≤ α i) ∧ a ∈ univ.pi G.actions ∧
      (∀ i, Continuous (f i)) ∧ (∀ i y, f i y ∈ Icc (0 : ℝ) 1) ∧ (∀ i, IsOpen (V i)) ∧
      x.1 ∈ univ.pi V ∧ (∀ i, ∀ y ∈ V i, f i y = 1) ∧
      (∀ y ∈ univ.pi G.actions, ∀ i, (∀ j ≠ i, f j (y j) ≠ 0) → α i ≤ G.ownPayoff y i (a i)) ∧
      ∀ y ∈ univ.pi G.actions, y ∈ univ.pi V → ∃ i, G.payoff y i < α i := by
    obtain ⟨α, hα, hsec, hlow⟩ := exists_secured hM hG x.2 (h x.1 x.2)
    choose a ha hsec using hsec
    have hev := eventually_nhdsWithin_iff.1 ((eventually_all.2 hsec).and hlow)
    rw [nhds_pi, Filter.Eventually, Filter.mem_pi'] at hev
    obtain ⟨I, U, hU, hUs⟩ := hev
    choose f hf hf₁ hf₀ V hV hxV hfV using fun i => exists_bump (hU i)
    have hUs' {y : ∀ i, E i} (hy : ∀ i, y i ∈ U i) (hyG : y ∈ univ.pi G.actions) :=
      hUs (fun i _ => hy i) hyG
    refine ⟨α, a, f, V, hα, fun i _ => ha i, hf, hf₁, hV, fun i _ => hxV i, hfV,
      fun y hy i hfy => ?_, fun y hy hyV => ?_⟩
    · have h₁ : ∀ j, update y i (x.1 i) j ∈ U j := by
        intro j
        rcases eq_or_ne j i with rfl | hj
        · simpa using mem_of_mem_nhds (hU j)
        · rw [update_of_ne hj]
          exact not_not.1 fun hn => hfy j hj (hf₀ j _ hn)
      have h₂ := (hUs' h₁ (update_mem_pi hy (x.2 i (mem_univ i)))).1 i
      simpa only [ownPayoff, update_idem] using h₂
    · refine (hUs' (fun i => ?_) hy).2
      by_contra hn
      exact zero_ne_one ((hf₀ i _ hn).symm.trans (hfV i _ (hyV i (mem_univ i))))
  choose α a f V hα ha hf hf₁ hV hxV hfV hsec hlow using hbox
  -- Finitely many boxes are enough.
  obtain ⟨t, ht⟩ := (isCompact_univ_pi hc).elim_finite_subcover (fun x => univ.pi (V x))
    (fun x => isOpen_set_pi finite_univ fun i _ => hV x i) fun x hx => mem_iUnion.2
      ⟨⟨x, hx⟩, hxV ⟨x, hx⟩⟩
  have : Nonempty t := by
    obtain ⟨x, hx⟩ := univ_pi_nonempty_iff.2 hne
    obtain ⟨k, hk, -⟩ := mem_iUnion₂.1 (ht hx)
    exact ⟨⟨k, hk⟩⟩
  let g (k : t) (i : N) (y : ∀ i, E i) : ℝ :=
    -(M + 1) + (α k i + (M + 1)) * ∏ j ∈ Finset.univ.erase i, f k j (y j)
  obtain ⟨w, hw₀, hw₁, hw⟩ := exists_weights (g := g)
    (fun k i => continuous_const.add (continuous_const.mul (continuous_finsetProd _ fun j _ =>
      (hf k j).comp (continuous_apply j))))
    (fun k i x b => by
      refine congrArg (fun r => -(M + 1) + (α k i + (M + 1)) * r) (Finset.prod_congr rfl
        fun j hj => ?_)
      rw [update_of_ne (Finset.ne_of_mem_erase hj)])
    fun k => a k
  set z : ∀ i, E i := fun i => ∑ k, w i k • a k i with hz
  have hzG : z ∈ univ.pi G.actions := fun i _ =>
    sum_smul_mem (hv i) (hw₀ i) (hw₁ i) fun k _ => ha k i (mem_univ i)
  -- What an action secures is at least its value in the new game.
  have hge (k : t) (i : N) : g k i z ≤ G.ownPayoff z i (a k i) := by
    have hp₀ : ∀ j ∈ Finset.univ.erase i, 0 ≤ f k j (z j) := fun j _ => (hf₁ k j _).1
    by_cases hp : ∀ j ≠ i, f k j (z j) ≠ 0
    · refine le_trans ?_ (hsec k z hzG i hp)
      have := mul_le_of_le_one_right (a := α k i + (M + 1)) (by linarith [hα k i])
        (Finset.prod_le_one₀ hp₀ fun j _ => (hf₁ k j _).2)
      dsimp only [g]
      linarith
    · push Not at hp
      obtain ⟨j, hj, h₀⟩ := hp
      have : ∏ j ∈ Finset.univ.erase i, f k j (z j) = 0 :=
        Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩) h₀
      dsimp only [g]
      rw [this, mul_zero, add_zero]
      linarith [(abs_le.1 (hM _ (update_mem_pi hzG (ha k i (mem_univ i))) i)).1,
        show G.ownPayoff z i (a k i) = G.payoff (update z i (a k i)) i from rfl]
  obtain ⟨k₀, hk₀, hzV⟩ := mem_iUnion₂.1 (ht hzG)
  obtain ⟨i, hi⟩ := hlow k₀ z hzG hzV
  refine absurd hi (not_lt.2 ?_)
  -- Player `i` only uses actions with the largest value.
  set m := ∑ l, w i l * g l i z with hm
  have hαm : α k₀ i ≤ m := by
    refine le_trans (le_of_eq ?_) (hw i ⟨k₀, hk₀⟩)
    have : ∏ j ∈ Finset.univ.erase i, f k₀ j (z j) = 1 :=
      Finset.prod_eq_one fun j _ => hfV k₀ j _ (hzV j (mem_univ j))
    change α k₀ i = -(M + 1) + (α k₀ i + (M + 1)) * ∏ j ∈ Finset.univ.erase i, f k₀ j (z j)
    rw [this]
    ring
  have hmax (k : t) (hk : 0 < w i k) : g k i z = m := by
    have h₀ : ∑ l, w i l * (m - g l i z) = 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw₁, one_mul, ← hm, sub_self]
    have h₁ := (Finset.sum_eq_zero_iff_of_nonneg fun l _ =>
      mul_nonneg (hw₀ i l) (sub_nonneg.2 (hw i l))).1 h₀ k (Finset.mem_univ k)
    linarith [(mul_eq_zero.1 h₁).resolve_left hk.ne']
  have hmem : z i ∈ {b ∈ G.actions i | m ≤ G.ownPayoff z i b} :=
    sum_smul_mem (hq z hzG i m) (hw₀ i) (hw₁ i) fun k hk =>
      ⟨ha k i (mem_univ i), (hmax k hk).ge.trans (hge k i)⟩
  have := hαm.trans hmem.2
  rwa [ownPayoff, update_eq_self] at this

/-- **Reny's theorem.** Let there be finitely many players with nonempty compact convex action sets.
Let the payoffs be bounded, and let the payoff of each player be quasi-concave in the own action. If
the game is better-reply secure, then it has a pure Nash equilibrium. The payoffs do not need to be
continuous, and the actions can be in spaces of infinite dimension.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), Theorem 49,
which does not mention that the payoffs are bounded. -/
theorem exists_isNashEquilibrium_of_isBetterReplySecure [Finite N]
    (hne : ∀ i, (G.actions i).Nonempty) (hc : ∀ i, IsCompact (G.actions i))
    (hb : ∃ M, ∀ x ∈ univ.pi G.actions, ∀ i, |G.payoff x i| ≤ M)
    (hq : ∀ x ∈ univ.pi G.actions, ∀ i, QuasiconcaveOn ℝ (G.actions i) (G.ownPayoff x i))
    (hG : G.IsBetterReplySecure) : ∃ σ, G.toStrategicGame.IsNashEquilibrium σ := by
  obtain ⟨M, hM⟩ := hb
  obtain ⟨x, hx, h⟩ := exists_forall_ownPayoff_le hne hc hM hq hG
  refine ⟨fun i => ⟨x i, hx i (mem_univ i)⟩, fun i ⟨a, ha⟩ => ?_⟩
  have hdev : (fun j => (StrategicGame.deviate (G := G.toStrategicGame)
      (fun j => ⟨x j, hx j (mem_univ j)⟩) i ⟨a, ha⟩ j).val) = update x i a := by
    ext1 j
    exact apply_update (fun j (y : G.actions j) => y.val) _ i _ j
  change G.payoff _ i ≤ G.payoff x i
  rw [hdev]
  exact h i a ha

/-- **The theorem of Debreu, Fan and Glicksberg.** A game with continuous payoffs has a pure Nash
equilibrium if the action sets are nonempty, compact and convex, and if the payoff of each player is
quasi-concave in the own action.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011),
Theorem 50. -/
theorem exists_isNashEquilibrium_of_quasiconcaveOn [Finite N]
    (hne : ∀ i, (G.actions i).Nonempty) (hc : ∀ i, IsCompact (G.actions i))
    (hcont : ∀ i, ContinuousOn (fun x => G.payoff x i) (univ.pi G.actions))
    (hq : ∀ x ∈ univ.pi G.actions, ∀ i, QuasiconcaveOn ℝ (G.actions i) (G.ownPayoff x i)) :
    ∃ σ, G.toStrategicGame.IsNashEquilibrium σ := by
  let := Fintype.ofFinite N
  refine exists_isNashEquilibrium_of_isBetterReplySecure hne hc ?_ hq
    (isBetterReplySecure_of_continuousOn hcont)
  choose C hC using fun i => (isCompact_univ_pi hc).exists_bound_of_continuousOn (hcont i)
  refine ⟨∑ i, |C i|, fun x hx i => (hC i x hx).trans ((le_abs_self _).trans ?_)⟩
  exact Finset.single_le_sum (f := fun i => |C i|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)

end

end GameTheoryLib.ConstrainedGame
