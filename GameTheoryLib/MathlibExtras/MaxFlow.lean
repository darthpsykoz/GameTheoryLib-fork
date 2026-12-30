module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Defs

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.Compact

/-!
# Maximal flows and minimal cuts

A network has finitely many vertices and directed edges, a source and a sink. A flow sends a real
amount through each edge, up to its capacity, and nothing is lost at the other vertices. A cut is a
set of vertices that contains the source but not the sink. Its capacity is the total capacity of
the edges that leave it.

The theorem of Ford and Fulkerson: the largest value of a flow is the smallest capacity of a cut.
The proof looks at the vertices to which one can send a little more. It mixes flows with small
weights, so no paths are needed.
-/

namespace GameTheoryLib.MathlibExtras

public section

/-- A directed graph with a source and a sink. Two vertices can be joined by several edges.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Definition 18.64, without the
capacities and the players. -/
structure FlowNetwork (V E : Type*) where
  /-- The vertex at which an edge starts. -/
  src : E → V
  /-- The vertex at which an edge ends. -/
  tgt : E → V
  /-- The vertex from which flows start. -/
  source : V
  /-- The vertex to which flows go. -/
  sink : V
  /-- The source and the sink are different. -/
  source_ne_sink : source ≠ sink

namespace FlowNetwork

variable {V E : Type*} [DecidableEq V] [Fintype E] (F : FlowNetwork V E)

/-- What arrives at a vertex minus what leaves it. -/
@[expose]
def net (f : E → ℝ) (v : V) : ℝ := ∑ e with F.tgt e = v, f e - ∑ e with F.src e = v, f e

/-- A flow respects the capacities `c`, and nothing is lost or gained between the source and the
sink.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Definition 18.66. -/
@[expose]
def IsFlow (c f : E → ℝ) : Prop :=
  (∀ e, 0 ≤ f e ∧ f e ≤ c e) ∧ ∀ v, v ≠ F.source → v ≠ F.sink → F.net f v = 0

/-- The edges that leave a set of vertices. -/
@[expose]
def cutEdges (X : Finset V) : Finset E := {e | F.src e ∈ X ∧ F.tgt e ∉ X}

variable {F} {c f : E → ℝ} {X : Finset V}

private theorem net_eq (f : E → ℝ) (v : V) : F.net f v =
    ∑ e, f e * ((if F.tgt e = v then 1 else 0) - if F.src e = v then 1 else 0) := by
  simp only [net, Finset.sum_filter, ← Finset.sum_sub_distrib, mul_sub, mul_ite, mul_one, mul_zero]

private theorem net_add (f g : E → ℝ) (v : V) : F.net (f + g) v = F.net f v + F.net g v := by
  simp only [net_eq, Pi.add_apply, add_mul, Finset.sum_add_distrib]

private theorem net_smul (a : ℝ) (f : E → ℝ) (v : V) : F.net (a • f) v = a * F.net f v := by
  simp only [net_eq, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

private theorem net_single [DecidableEq E] (e : E) (a : ℝ) (v : V) : F.net (Pi.single e a) v =
    a * ((if v = F.tgt e then 1 else 0) - if v = F.src e then 1 else 0) := by
  rw [net_eq, Finset.sum_eq_single e (fun e' _ h => by rw [Pi.single_eq_of_ne h, zero_mul])
    fun h => absurd (Finset.mem_univ e) h, Pi.single_eq_same]
  simp only [@eq_comm _ v]

/-- The value of a flow is what crosses a cut, minus what comes back.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), equation (18.148). -/
theorem IsFlow.net_sink_eq [Fintype V] (hf : F.IsFlow c f) (hs : F.source ∈ X) (ht : F.sink ∉ X) :
    F.net f F.sink = ∑ e ∈ F.cutEdges X, f e - ∑ e ∈ F.cutEdges Xᶜ, f e := by
  have h₁ : ∑ v ∈ Xᶜ, F.net f v = F.net f F.sink :=
    Finset.sum_eq_single_of_mem _ (Finset.mem_compl.2 ht) fun v hv hvt =>
      hf.2 v (fun h => Finset.mem_compl.1 hv (h ▸ hs)) hvt
  simp only [← h₁, net_eq, cutEdges, Finset.sum_filter]
  rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq]
  by_cases h₁ : F.src e ∈ X <;> by_cases h₂ : F.tgt e ∈ X <;> simp [h₁, h₂]

/-- The value of a flow is at most the capacity of a cut.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Theorem 18.74, first part. -/
theorem IsFlow.net_sink_le [Finite V] (hf : F.IsFlow c f) (hs : F.source ∈ X) (ht : F.sink ∉ X) :
    F.net f F.sink ≤ ∑ e ∈ F.cutEdges X, c e := by
  let := Fintype.ofFinite V
  rw [hf.net_sink_eq hs ht]
  exact (sub_le_self _ (Finset.sum_nonneg fun e _ => (hf.1 e).1)).trans
    (Finset.sum_le_sum fun e _ => (hf.1 e).2)

/-- There is a flow with the largest value. -/
private theorem exists_isMaxOn (hc : 0 ≤ c) :
    ∃ f, F.IsFlow c f ∧ ∀ g, F.IsFlow c g → F.net g F.sink ≤ F.net f F.sink := by
  have hcont (v : V) : Continuous fun f => F.net f v :=
    (continuous_finsetSum _ fun e _ => continuous_apply e).sub
      (continuous_finsetSum _ fun e _ => continuous_apply e)
  have hcomp : IsCompact {f | F.IsFlow c f} := by
    refine (isCompact_Icc (a := (0 : E → ℝ)) (b := c)).of_isClosed_subset ?_
      fun f hf => ⟨fun e => (hf.1 e).1, fun e => (hf.1 e).2⟩
    have h₁ : IsClosed {f : E → ℝ | ∀ e, 0 ≤ f e ∧ f e ≤ c e} := by
      rw [Set.ofPred_forall]
      exact isClosed_iInter fun e => (isClosed_le continuous_const (continuous_apply e)).inter
        (isClosed_le (continuous_apply e) continuous_const)
    have h₂ : IsClosed {f : E → ℝ | ∀ v, v ≠ F.source → v ≠ F.sink → F.net f v = 0} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun v => isClosed_iInter fun _ => isClosed_iInter fun _ =>
        isClosed_eq (hcont v) continuous_const
    exact h₁.inter h₂
  obtain ⟨f, hf, hmax⟩ := hcomp.exists_isMaxOn
    ⟨0, fun e => ⟨le_rfl, hc e⟩, fun v _ _ => by simp [net]⟩ (hcont F.sink).continuousOn
  exact ⟨f, hf, fun g hg => hmax hg⟩

/-- **Theorem of Ford and Fulkerson.** Some flow has a value that is equal to the capacity of a cut.
By `IsFlow.net_sink_le`, this flow is maximal and this cut is minimal.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Theorem 18.74. -/
theorem exists_isFlow_net_eq [Finite V] (F : FlowNetwork V E) (hc : 0 ≤ c) :
    ∃ f, F.IsFlow c f ∧ ∃ X : Finset V, F.source ∈ X ∧ F.sink ∉ X ∧
      F.net f F.sink = ∑ e ∈ F.cutEdges X, c e := by
  classical
  let := Fintype.ofFinite V
  obtain ⟨f, hf, hmax⟩ := F.exists_isMaxOn hc
  -- The vertices to which a positive amount `a` can be sent in addition.
  let P (v : V) : Prop := ∃ a > 0, ∃ g : E → ℝ, (∀ e, 0 ≤ g e ∧ g e ≤ c e) ∧
    ∀ w, F.net g w = F.net f w + a * ((if w = v then 1 else 0) - if w = F.source then 1 else 0)
  have hsource : P F.source := ⟨1, one_pos, f, hf.1, fun w => by ring⟩
  have hsink : ¬ P F.sink := by
    rintro ⟨a, ha, g, hg, hnet⟩
    have h := hmax g ⟨hg, fun v hs ht => by rw [hnet, hf.2 v hs ht]; simp [hs, ht]⟩
    rw [hnet, ite_eq_left rfl, ite_eq_right F.source_ne_sink.symm] at h
    linarith
  -- One can use an edge that is not full, and send back what comes through an edge.
  have hout (e : E) (he : P (F.src e)) (hlt : f e < c e) : P (F.tgt e) := by
    obtain ⟨a, ha, g, hg, hnet⟩ := he
    let d := c e - f e
    have hd : 0 < d := sub_pos.2 hlt
    let t := d / (d + a)
    have ht : 0 < t := by positivity
    have ht' : 1 - t = a / (d + a) := by simp only [t]; field_simp; ring
    have ht₁ : 0 ≤ 1 - t := by rw [ht']; positivity
    have hta : t * a = (1 - t) * d := by rw [ht']; simp only [t]; ring
    refine ⟨t * a, by positivity, (1 - t) • f + t • g + Pi.single e (t * a), fun e' => ?_,
      fun w => ?_⟩
    · have h₁ := mul_nonneg ht₁ (hf.1 e').1
      have h₂ := mul_nonneg ht.le (hg e').1
      have h₃ := mul_le_mul_of_nonneg_left (hg e').2 ht.le
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rcases eq_or_ne e' e with rfl | hne
      · rw [Pi.single_eq_same, hta]
        have := mul_nonneg ht₁ hd.le
        constructor
        · linarith
        · simp only [d]
          linarith
      · rw [Pi.single_eq_of_ne hne, add_zero]
        have h₄ := mul_le_mul_of_nonneg_left (hf.1 e').2 ht₁
        constructor <;> linarith
    · rw [net_add, net_add, net_smul, net_smul, net_single, hnet]
      ring
  have hin (e : E) (he : P (F.tgt e)) (hlt : 0 < f e) : P (F.src e) := by
    obtain ⟨a, ha, g, hg, hnet⟩ := he
    let t := f e / (f e + a)
    have ht : 0 < t := by positivity
    have ht' : 1 - t = a / (f e + a) := by simp only [t]; field_simp; ring
    have ht₁ : 0 ≤ 1 - t := by rw [ht']; positivity
    have hta : t * a = (1 - t) * f e := by rw [ht']; simp only [t]; ring
    refine ⟨t * a, by positivity, (1 - t) • f + t • g + Pi.single e (-(t * a)), fun e' => ?_,
      fun w => ?_⟩
    · have h₂ := mul_nonneg ht.le (hg e').1
      have h₃ := mul_le_mul_of_nonneg_left (hg e').2 ht.le
      have h₄ := mul_le_mul_of_nonneg_left (hf.1 e').2 ht₁
      have h₁ := mul_nonneg ht₁ (hf.1 e').1
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rcases eq_or_ne e' e with rfl | hne
      · rw [Pi.single_eq_same, hta]
        constructor <;> linarith
      · rw [Pi.single_eq_of_ne hne, add_zero]
        constructor <;> linarith
    · rw [net_add, net_add, net_smul, net_smul, net_single, hnet]
      ring
  refine ⟨f, hf, ({v | P v} : Finset V), by simpa using hsource, by simpa using hsink, ?_⟩
  rw [hf.net_sink_eq (X := {v | P v}) (by simpa using hsource) (by simpa using hsink),
    Finset.sum_eq_zero (s := F.cutEdges _ᶜ), sub_zero]
  · refine Finset.sum_congr rfl fun e he => ?_
    simp only [cutEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he
    exact (hf.1 e).2.eq_of_not_lt fun h => he.2 (hout e he.1 h)
  · intro e he
    simp only [cutEdges, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl,
      not_not] at he
    exact ((hf.1 e).1.eq_of_not_lt fun h => he.1 (hin e he.2 h)).symm

end FlowNetwork

end

end GameTheoryLib.MathlibExtras
