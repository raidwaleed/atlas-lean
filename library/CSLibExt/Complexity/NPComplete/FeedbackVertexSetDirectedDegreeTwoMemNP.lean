/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FeedbackVertexSetDirectedDegreeTwoDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import MathlibExt.Combinatorics.Digraph.FiniteDAG
import Mathlib.Order.Fin.Basic

/-!
# Feedback vertex set on digraphs of in- and out-degree at most two belongs to NP

Delete just the arcs **leaving** a chosen vertex. This breaks the same closed walks as
vertex deletion. A topological order of the resulting digraph need only be recorded at
arc tails: for each surviving arc the verifier asks for a rank at its tail strictly below
all recorded ranks at its head. Along a surviving cycle the minimum ranks would increase
strictly back to the starting vertex. Sinks need no rank.

The certificate lists the deleted vertices and the ranks. The verifier bounds in-degrees
only at arc heads and out-degrees only at arc tails, since all others are zero. A yes-instance
has an accepted certificate of encoded length at most quadratic in that of the instance, even
with exponentially many isolated vertices.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetDirectedDegreeTwo

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

/-- A list of pairs of natural numbers. It lists the arcs `(u, v)` of a digraph or, as a table of
ranks, pairs `(v, r)` of a vertex `v` and a rank `r`. -/
abbrev Edges := List (ℕ × ℕ)

/-! ### Sparse ranks -/

/-- **Covered arcs.** The list `D` of deleted vertices and the table `R` of ranks cover the arc
`e = (u, v)` when `u` is deleted, or when `R` gives `u` some rank that is smaller than every rank
that `R` gives to `v`. A vertex may have several ranks or none. If `v` has none, for example because
no arc starts at `v`, then any rank of `u` is enough. -/
def Covered (D : List ℕ) (R : Edges) (e : ℕ × ℕ) : Prop :=
  e.1 ∈ D ∨ ∃ a ∈ R, a.1 = e.1 ∧ ∀ b ∈ R, b.1 ≠ e.2 ∨ a.2 < b.2

/-- **Sparse ranks show feasibility.** If the list `D` has at most `K` entries, where `K` is the
bound of the instance, and `D` and `R` cover every arc, then the instance has a feedback vertex set
of at most `K` vertices. There is no condition on the list of arcs or on the degrees. -/
theorem feasible_of_ranks {i : FeedbackVertexSetDirectedInstance} {D : List ℕ}
    {R : Edges} (hd : D.length ≤ i.2.2) (hr : ∀ e ∈ i.2.1, Covered D R e) :
    FeedbackVertexSetDirectedFeasible i := by
  let S := Finset.univ.filter fun v : Fin i.1 => v.val ∈ D
  have mem (v : Fin i.1) : v ∈ S ↔ v.val ∈ D := by simp [S]
  refine ⟨S, ?_, ?_⟩
  · exact (Finset.card_le_card_of_injOn Fin.val
      (fun v hv => List.mem_toFinset.mpr ((mem v).mp hv)) Fin.val_injective.injOn).trans
      ((List.toFinset_card_le D).trans hd)
  intro m f hc
  by_contra! avoid
  have step (j : Fin (m + 1)) : ∃ a ∈ R, a.1 = (f j.castSucc).val ∧
      ∀ b ∈ R, b.1 ≠ (f j.succ).val ∨ a.2 < b.2 :=
    (hr _ (hc.2 j)).resolve_left (fun h => avoid _ ((mem _).mpr h))
  let ranks (v : Fin i.1) : Set ℕ := {r | (v.val, r) ∈ R}
  have present (j : Fin (m + 2)) : (ranks (f j)).Nonempty := by
    have atTail (k : Fin (m + 1)) : (ranks (f k.castSucc)).Nonempty := by
      obtain ⟨a, ha, he, _⟩ := step k
      exact ⟨a.2, by change (_, _) ∈ R; rw [← he]; exact ha⟩
    induction j using Fin.lastCases with
    | last => rw [← hc.1]; exact atTail 0
    | cast k => exact atTail k
  have inc : StrictMono fun j => sInf (ranks (f j)) := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro j
    obtain ⟨a, ha, he, hlt⟩ := step j
    have hmem : a.2 ∈ ranks (f j.castSucc) := by
      change (_, _) ∈ R
      rw [← he]
      exact ha
    exact (Nat.sInf_le hmem).trans_lt
      ((hlt (_, _) (Nat.sInf_mem (present j.succ))).resolve_left (not_not.mpr rfl))
  have h := inc (show (0 : Fin (m + 2)) < Fin.last (m + 1) from
    Fin.mk_lt_mk.mpr (Nat.zero_lt_succ m))
  simp only [hc.1, lt_self_iff_false] at h

/-- **Feasible instances have short sparse ranks.** Let the arcs of an instance be distinct, join
two different vertices and have both ends below the number `n` of vertices. If the instance has a
feedback vertex set of at most `K` vertices, where `K` is its bound, then some list `D` of at most
`K` vertices and some table `R` of ranks cover every arc. Neither of the two lists is longer than
the list of arcs, and all numbers in them, the ranks included, are below `n`. -/
theorem ranks_of_feasible {i : FeedbackVertexSetDirectedInstance} (hw : SimpleArcs i)
    (hf : FeedbackVertexSetDirectedFeasible i) :
    ∃ (D : List ℕ) (R : Edges), D.length ≤ i.2.2 ∧ (∀ e ∈ i.2.1, Covered D R e) ∧
      D.length ≤ i.2.1.length ∧ (∀ v ∈ D, v < i.1) ∧ R.length ≤ i.2.1.length ∧
      ∀ a ∈ R, a.1 < i.1 ∧ a.2 < i.1 := by
  classical
  obtain ⟨S, hs, hit⟩ := hf
  let G : Digraph (Fin i.1) := ⟨fun u v => Arc i u v ∧ u ∉ S⟩
  have dag : G.IsAcyclic := by
    intro u hu
    obtain ⟨v, huv, back⟩ := Relation.TransGen.head'_iff.mp hu
    obtain ⟨l, hl, last⟩ := List.exists_isChain_cons_of_relationReflTransGen back
    let f (j : Fin (l.length + 2)) := (u :: v :: l)[j.val]'j.isLt
    have close : f 0 = f (Fin.last (l.length + 1)) := by
      rw [List.getLast_eq_getElem] at last
      exact last.symm
    have step (j : Fin (l.length + 1)) : G.Adj (f j.castSucc) (f j.succ) :=
      (List.IsChain.cons_cons huv hl).getElem j.val (Nat.succ_lt_succ j.isLt)
    obtain ⟨j, hj⟩ := hit l.length f ⟨close, fun k => (step k).1⟩
    induction j using Fin.lastCases with
    | last => rw [← close] at hj; exact (step 0).2 hj
    | cast k => exact (step k).2 hj
  obtain ⟨σ, hσ⟩ := dag.exists_isTopologicalOrder
  let T := (i.2.1.map Prod.fst).toFinset ∩ S.image Fin.val
  let row (e : ℕ × ℕ) := (e.1, if h : e.1 < i.1 then (σ ⟨e.1, h⟩).val else 0)
  refine ⟨T.toList, i.2.1.map row, ?_, ?_, ?_, ?_, by simp, ?_⟩
  · rw [Finset.length_toList]
    exact (Finset.card_le_card Finset.inter_subset_right).trans (Finset.card_image_le.trans hs)
  · intro e he
    obtain ⟨hu, hv, _⟩ := hw.2 e he
    by_cases h : (⟨e.1, hu⟩ : Fin i.1) ∈ S
    · left
      exact Finset.mem_toList.mpr (Finset.mem_inter.mpr
        ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨e, he, rfl⟩), Finset.mem_image.mpr ⟨_, h, rfl⟩⟩)
    right
    refine ⟨row e, List.mem_map.mpr ⟨e, he, rfl⟩, rfl, ?_⟩
    refine fun b hb => or_iff_not_imp_left.mpr fun hbe => ?_
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hb
    replace hbe : a.1 = e.2 := not_not.mp hbe
    have hlt := hσ (u := ⟨e.1, hu⟩) (v := ⟨e.2, hv⟩) ⟨he, h⟩
    simpa only [row, hbe, hu, hv, ↓reduceDIte] using Fin.lt_def.mp hlt
  · rw [Finset.length_toList]
    exact (Finset.card_le_card Finset.inter_subset_left).trans
      ((List.toFinset_card_le _).trans (by simp))
  · intro v hv
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp (Finset.mem_toList.mp hv)).2
    exact u.isLt
  · intro a ha
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
    have hu := (hw.2 e he).1
    exact ⟨hu, by simpa [row, hu] using (σ ⟨e.1, hu⟩).isLt⟩

/-! ### The verifier on decoded values -/

-- In-degrees matter only at arc heads and out-degrees only at arc tails: all others are zero.
private theorem degree_iff {i : FeedbackVertexSetDirectedInstance} (h : SimpleArcs i) :
    DegreeAtMost i 2 ↔ ∀ e ∈ i.2.1, (i.2.1.filter fun a => a.2 = e.2).length ≤ 2 ∧
      (i.2.1.filter fun a => a.1 = e.1).length ≤ 2 := by
  refine ⟨fun hd e he => ⟨(hd _ (h.2 e he).2.1).1, (hd _ (h.2 e he).1).2⟩, fun hd v _ => ?_⟩
  constructor <;> by_contra! hv <;>
    obtain ⟨e, he⟩ := List.exists_mem_of_length_pos (Nat.zero_lt_of_lt hv) <;>
    obtain ⟨hm, rfl⟩ := by simpa using he
  · exact hv.not_ge (hd e hm).1
  · exact hv.not_ge (hd e hm).2

-- A certificate `(D, R)` lists the deleted vertices and the ranks, as pairs `(v, r)`.
private def Check (i : FeedbackVertexSetDirectedInstance) (c : List ℕ × Edges) : Prop :=
  SimpleArcs i ∧ (∀ e ∈ i.2.1, (i.2.1.filter fun a => a.2 = e.2).length ≤ 2 ∧
      (i.2.1.filter fun a => a.1 = e.1).length ≤ 2) ∧
    0 < i.2.2 ∧ i.2.2 ≤ i.1 ∧ c.1.length ≤ i.2.2 ∧ ∀ e ∈ i.2.1, Covered c.1 c.2 e

private instance instDecidableCheck (i : FeedbackVertexSetDirectedInstance)
    (c : List ℕ × Edges) : Decidable (Check i c) := by
  unfold Check SimpleArcs Covered
  infer_instance

attribute [local fun_prop] PolyRaw.le in
private theorem polyCheck : PolyRaw fun q : FeedbackVertexSetDirectedInstance × List ℕ × Edges =>
    decide (Check q.1 q.2) := by
  simp only [Check, SimpleArcs, Covered, ← List.dedup_eq_self, ne_eq, Bool.decide_and,
    Bool.decide_or, decide_not, List.decide_forall_mem, List.decide_exists_mem]
  fun_prop

private theorem complete {i : FeedbackVertexSetDirectedInstance} (h : WellFormed i)
    (hf : FeedbackVertexSetDirectedFeasible i) :
    ∃ c, Check i c ∧ (bitEncode c).length ≤ 10 * ((bitEncode i).length + 1) ^ 2 := by
  obtain ⟨D, R, hk, hcov, hd, hdv, hr, hrv⟩ := ranks_of_feasible h.1 hf
  refine ⟨(D, R), ⟨h.1, (degree_iff h.1).mp h.2.1, h.2.2.1, h.2.2.2, hk, hcov⟩, ?_⟩
  have hE : i.2.1.length ≤ (bitEncode i).length := (PolyRaw.length_le_encode_list _).trans
    ((PolyRaw.length_encode_fst_le i.2).trans (PolyRaw.length_encode_snd_le i))
  have size {v : ℕ} (hv : v < i.1) : (bitEncode v).length ≤ (bitEncode i).length :=
    (PolyRaw.length_encode_nat_mono hv.le).trans (PolyRaw.length_encode_fst_le i)
  have hD := (PolyRaw.length_encode_list_le D _ fun v hv => size (hdv v hv)).trans
    (Nat.mul_le_mul_right _ (hd.trans hE))
  have hR := (PolyRaw.length_encode_list_le R (3 * (bitEncode i).length + 1) fun a ha => by
    have h₁ := size (hrv a ha).1
    have h₂ := size (hrv a ha).2
    rw [PolyRaw.length_encode_prod]
    omega).trans (Nat.mul_le_mul_right _ (hr.trans hE))
  rw [PolyRaw.length_encode_prod]
  linarith

/-- **FEEDBACK VERTEX SET belongs to NP on digraphs with in- and out-degree at most 2.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem feedbackVertexSetDirectedDegreeTwo_mem_NP :
    feedbackVertexSetDirectedDegreeTwoDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have ce := polyCanonical_list (polyCanonical_prod cn cn)
  have dn := polyDecodable_nat
  have de := polyDecodable_list (polyDecodable_prod dn dn)
  refine mem_NP_of_polyRaw (α := FeedbackVertexSetDirectedInstance) (β := List ℕ × Edges)
    (polyCanonical_prod cn (polyCanonical_prod ce cn))
    (polyDecodable_prod dn (polyDecodable_prod de dn))
    (polyCanonical_prod (polyCanonical_list cn) ce) (polyDecodable_prod (polyDecodable_list dn) de)
    (P := fun i => WellFormed i ∧ FeedbackVertexSetDirectedFeasible i) (fun x => ?_) polyCheck
    (fun i c hc => ?_) (10 * (Polynomial.X + 1) ^ 2) fun i h => by simpa using complete h.1 h.2
  · cases h : bitDecode (α := FeedbackVertexSetDirectedInstance) x <;>
      simp [feedbackVertexSetDirectedDegreeTwoDec, h]
  · obtain ⟨hw, hd, hpos, hle, hk, hcov⟩ := of_decide_eq_true hc
    exact ⟨⟨hw, (degree_iff hw).mpr hd, hpos, hle⟩, feasible_of_ranks hk hcov⟩

end MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetDirectedDegreeTwo
