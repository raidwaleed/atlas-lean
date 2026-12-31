/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Graph.HoffmanCirculation
import Mathlib.Algebra.Order.Group.MinMax
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith

/-!
# Bounded flows with signed lower bounds and prescribed net inflows

The auxiliary network has vertices `V ⊕ Bool`, with `false` for the source and `true` for
the sink. Its arcs are the old arcs, one source arc per vertex and one sink arc per vertex.
A zero capacity forces zero flow, so the extra entries at vertices of the wrong sign do not
change the feasible values. The value is the sum on the source arcs, since none enters the
source.
-/

@[expose] public section

namespace SupplyFlow

open MathlibExt.Combinatorics.Graph.ArcNetwork
open Sum (inl inr)

variable {V E : Type*}

/-- Tails of the auxiliary arcs: the old tails, the new source, and the old vertices. -/
def auxTail (tail : E → V) : E ⊕ V ⊕ V → V ⊕ Bool :=
  Sum.elim (inl ∘ tail) (Sum.elim (fun _ => inr false) inl)

/-- Heads of the auxiliary arcs: the old heads, the old vertices, and the new sink. -/
def auxHead (head : E → V) : E ⊕ V ⊕ V → V ⊕ Bool :=
  Sum.elim (inl ∘ head) (Sum.elim inl (fun _ => inr true))

/-- For residual capacities `c` and remaining net inflows `r`, keep `c` on the old arcs,
supply `-r v` from the source where `r v < 0`, and send `r v` to the sink where `0 < r v`.
All other terminal arcs have capacity zero. -/
noncomputable def auxCapacity (c : E → ℝ) (r : V → ℝ) : E ⊕ V ⊕ V → ℝ :=
  Sum.elim c (Sum.elim (fun v => max (-r v) 0) (fun v => max (r v) 0))

variable [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

private lemma source_value (tail head : E → V) (F : E ⊕ V ⊕ V → ℝ) :
    -((incidenceMatrix (auxTail tail) (auxHead head)).mulVec F (inr false)) =
      ∑ v, F (inr (inl v)) := by
  simp [incidence_mulVec, Finset.sum_filter, Fintype.sum_sum_type, auxHead, auxTail]

private lemma balance_iff (tail head : E → V) (F : E ⊕ V ⊕ V → ℝ) (v : V) :
    (incidenceMatrix (auxTail tail) (auxHead head)).mulVec F (inl v) = 0 ↔
      (incidenceMatrix tail head).mulVec (F ∘ inl) v = F (inr (inr v)) - F (inr (inl v)) := by
  simp only [auxTail, auxHead, incidence_mulVec, Finset.sum_filter, Fintype.sum_sum_type,
    Sum.elim_inl, Function.comp_apply, inl.injEq, Sum.elim_inr, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, reduceCtorEq, Finset.sum_const_zero, add_zero, zero_add]
  constructor <;> intro h <;> linarith

private lemma restriction_balance {tail head : E → V} {c : E → ℝ} {r : V → ℝ}
    {F : E ⊕ V ⊕ V → ℝ}
    (hF : IsArcFeasible (auxTail tail) (auxHead head) (auxCapacity c r) (inr false) (inr true) F)
    (hs : (∑ v, F (inr (inl v))) = ∑ v, max (-r v) 0)
    (ht : (∑ v, F (inr (inl v))) = ∑ v, max (r v) 0) :
    (incidenceMatrix tail head).mulVec (F ∘ inl) = r := by
  have bal (v : V) := (balance_iff tail head F v).mp (hF.2.2 (inl v) (by simp) (by simp))
  have total : (∑ v, F (inr (inr v))) = ∑ v, F (inr (inl v)) := by
    have hz := sum_incidenceMatrix_mulVec_eq_zero tail head (F ∘ inl)
    simp_rw [bal, Finset.sum_sub_distrib] at hz
    exact sub_eq_zero.mp hz
  have src (v : V) : F (inr (inl v)) ≤ max (-r v) 0 := hF.2.1 (inr (inl v))
  have dst (v : V) : F (inr (inr v)) ≤ max (r v) 0 := hF.2.1 (inr (inr v))
  funext v
  rw [bal, (Finset.sum_eq_sum_iff_of_le fun i _ => src i).mp hs v (Finset.mem_univ _),
    (Finset.sum_eq_sum_iff_of_le fun i _ => dst i).mp (total.trans ht) v (Finset.mem_univ _),
    max_zero_sub_max_neg_zero_eq_self]

private lemma extend_flow {tail head : E → V} {l u f : E → ℝ} {b : V → ℝ}
    (hf : IsBoundedFlow tail head l u b f) :
    let r := b - (incidenceMatrix tail head).mulVec l
    IsArcFeasible (auxTail tail) (auxHead head) (auxCapacity (u - l) r) (inr false) (inr true)
      (auxCapacity (f - l) r) := by
  intro r
  refine ⟨?_, ?_, ?_⟩
  · rintro (e | v | v)
    · exact sub_nonneg.mpr (hf.1 e)
    · exact le_max_right _ _
    · exact le_max_right _ _
  · rintro (e | v | v)
    · exact sub_le_sub_right (hf.2.1 e) (l e)
    · exact le_rfl
    · exact le_rfl
  · rintro (v | (_ | _)) hs ht
    · apply (balance_iff tail head _ v).mpr
      change (incidenceMatrix tail head).mulVec (f - l) v = max (r v) 0 - max (-r v) 0
      rw [Matrix.mulVec_sub, hf.2.2, max_zero_sub_max_neg_zero_eq_self]
    · exact (hs rfl).elim
    · exact (ht rfl).elim

/-- On a finite directed graph with real arc bounds `l ≤ u` of either sign and prescribed
net inflows `b` summing to zero, the auxiliary maximum exists. It equals the sum of the
positive entries of `r = b - B l` exactly when a bounded flow exists. Every auxiliary flow
of this value gives a bounded flow by adding `l` to its restriction to the original arcs.
For integer-valued data, feasibility implies integral feasibility.

This is the signed reduction on the ATLAS page *Flows with bounds of any sign and supplies
by maximum flow*. The proof uses `ArcNetwork.incidenceMatrix`, `ArcNetwork.arc_max_flow_min_cut`,
and `ArcNetwork.exists_int_boundedFlow`. The references below concern nonnegative lower bounds.

Source: J. Kleinberg and É. Tardos, *Algorithm Design*, Pearson, 2005, §7.7 (not read; unverified)

Source: K. Wayne, lecture slides for Kleinberg and Tardos, *Algorithm Design*, *7. Network
Flow II*, 14 January 2020, §7.7, Circulation with supplies, demands, and lower bounds,
slides 45–49, <https://www.cs.princeton.edu/~wayne/kleinberg-tardos/pdf/07NetworkFlowII-2x2.pdf>
(not read; unverified) -/
theorem saturated_auxiliary_arcs (tail head : E → V) (l u : E → ℝ) (b : V → ℝ)
    (hlu : l ≤ u) (hb : ∑ v, b v = 0) :
    let r := b - (incidenceMatrix tail head).mulVec l
    let D := ∑ v with 0 < r v, r v
    let feasible := IsArcFeasible (auxTail tail) (auxHead head) (auxCapacity (u - l) r)
      (inr false) (inr true)
    let values := {z : ℝ | ∃ F, feasible F ∧ z = ∑ v, F (inr (inl v))}
    (∃ m, IsGreatest values m) ∧
    ((∃ f, IsBoundedFlow tail head l u b f) ↔ IsGreatest values D) ∧
    (∀ F, feasible F → (∑ v, F (inr (inl v))) = D →
      IsBoundedFlow tail head l u b (l + F ∘ inl)) ∧
    ((∀ e, ∃ x y : ℤ, l e = x ∧ u e = y) → (∀ v, ∃ z : ℤ, b v = z) →
      (∃ f, IsBoundedFlow tail head l u b f) →
      ∃ f : E → ℤ, IsBoundedFlow tail head l u b (fun e => (f e : ℝ))) := by
  intro r D feasible values
  have sink : (∑ v, max (r v) 0) = D := by
    unfold D
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun v _ => ?_
    split_ifs with hv
    · exact max_eq_left hv.le
    · exact max_eq_right (le_of_not_gt hv)
  have source : (∑ v, max (-r v) 0) = D := by
    rw [← sink, eq_comm, ← sub_eq_zero, ← Finset.sum_sub_distrib]
    simp only [max_zero_sub_max_neg_zero_eq_self, r, Pi.sub_apply, Finset.sum_sub_distrib,
      hb, sum_incidenceMatrix_mulVec_eq_zero, sub_self]
  have recover (F) (hF : feasible F) (hD : (∑ v, F (inr (inl v))) = D) :
      IsBoundedFlow tail head l u b (l + F ∘ inl) := by
    refine ⟨fun e => le_add_of_nonneg_right (hF.1 (inl e)), fun e => ?_, ?_⟩
    · exact le_sub_iff_add_le'.mp (hF.2.1 (inl e))
    · rw [Matrix.mulVec_add, restriction_balance hF (hD.trans source.symm) (hD.trans sink.symm)]
      exact add_sub_cancel _ _
  refine ⟨?_, ⟨?_, ?_⟩, recover, ?_⟩
  · have cap : ∀ e, 0 ≤ auxCapacity (u - l) r e := by
      rintro (e | v | v)
      · exact sub_nonneg.mpr (hlu e)
      · exact le_max_right _ _
      · exact le_max_right _ _
    obtain ⟨F, hF, hmax, _⟩ := arc_max_flow_min_cut (auxTail tail) (auxHead head) _ cap
      (inr false) (inr true) (by simp)
    refine ⟨_, ⟨F, hF, rfl⟩, ?_⟩
    rintro _ ⟨F', hF', rfl⟩
    simpa only [source_value] using hmax F' hF'
  · rintro ⟨f, hf⟩
    refine ⟨⟨auxCapacity (f - l) r, extend_flow hf, source.symm⟩, ?_⟩
    rintro _ ⟨F, hF, rfl⟩
    exact (Finset.sum_le_sum fun v _ => hF.2.1 (inr (inl v))).trans_eq source
  · rintro ⟨⟨F, hF, hD⟩, _⟩
    exact ⟨_, recover F hF hD.symm⟩
  · intro he hv hf
    choose L U hL hU using he
    choose B hB using hv
    rw [funext hL, funext hU, funext hB] at hf ⊢
    exact exists_int_boundedFlow tail head L U B hf

end SupplyFlow
