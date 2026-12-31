/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.BipartiteCrossingNumberDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# BIPARTITE CROSSING NUMBER belongs to NP

A yes-instance has an accepted certificate consisting of the two vertex orders. Its encoding
is no longer than the canonical encoding of the instance, since permuting a list preserves
the total length of its encoded entries.

The verifier checks the two permutations and the edge endpoints on decoded lists. Counting
crossings over the product of the edge list with itself keeps every copy of a parallel edge.
-/

namespace MetaMathlibExt.Complexity.NPComplete.BipartiteCrossingNumber

open BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open OneSidedCrossingMinimization (crossings)

private abbrev Orders := List ℕ × List ℕ

private def layer (l t : List ℕ) : Bool :=
  decide (l.dedup = l) && decide (t.dedup = t) &&
    t.all (fun a => decide (a ∈ l)) && l.all (fun a => decide (a ∈ t))

private theorem layer_iff {l t : List ℕ} : layer l t = true ↔ l.Nodup ∧ t.Perm l := by
  simp only [layer, Bool.and_eq_true, decide_eq_true_eq, List.dedup_eq_self, List.all_eq_true]
  constructor
  · rintro ⟨⟨⟨nl, nt⟩, sub⟩, sup⟩
    exact ⟨nl, (List.perm_ext_iff_of_nodup nt nl).mpr fun a => ⟨sub a, sup a⟩⟩
  · rintro ⟨nl, perm⟩
    exact ⟨⟨⟨nl, perm.symm.nodup nl⟩, fun _ => perm.mem_iff.mp⟩, fun _ => perm.mem_iff.mpr⟩

private def verify (z : BipartiteCrossingNumberInstance × Orders) : Bool :=
  let i := z.1
  let o := z.2
  layer i.1 o.1 && layer i.2.1 o.2 &&
    i.2.2.1.all (fun e => decide (e.1 ∈ i.1 ∧ e.2 ∈ i.2.1)) &&
    decide (crossings o.1 o.2 i.2.2.1 ≤ i.2.2.2)

private theorem verify_iff {i : BipartiteCrossingNumberInstance} {o : Orders} :
    verify (i, o) = true ↔ WellFormed i ∧ o.1.Perm i.1 ∧ o.2.Perm i.2.1 ∧
      crossings o.1 o.2 i.2.2.1 ≤ i.2.2.2 := by
  simp only [verify, Bool.and_eq_true, layer_iff, List.all_eq_true, decide_eq_true_eq, WellFormed]
  tauto

attribute [local fun_prop] PolyRaw.le

private theorem polyVerify : PolyRaw verify := by
  unfold verify
  simp only [layer, crossings, List.product, List.countP_eq_length_filter]
  fun_prop

/-- **BIPARTITE CROSSING NUMBER belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem bipartiteCrossingNumber_mem_NP :
    bipartiteCrossingNumberDec ∈ Cslib.Complexity.NP := by
  have cv := polyCanonical_list polyCanonical_nat
  have dv := polyDecodable_list polyDecodable_nat
  have ce := polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat)
  have de := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  refine mem_NP_of_polyRaw
    (polyCanonical_prod cv (polyCanonical_prod cv (polyCanonical_prod ce polyCanonical_nat)))
    (polyDecodable_prod dv (polyDecodable_prod dv (polyDecodable_prod de polyDecodable_nat)))
    (polyCanonical_prod cv cv) (polyDecodable_prod dv dv)
    (P := fun i => WellFormed i ∧ BipartiteCrossingNumberFeasible i) ?_ polyVerify ?_
    Polynomial.X ?_
  · intro x
    cases hx : bitDecode (α := BipartiteCrossingNumberInstance) x <;>
      simp [bipartiteCrossingNumberDec, hx]
  · intro i o h
    obtain ⟨hw, hp⟩ := verify_iff.mp h
    exact ⟨hw, o.1, o.2, hp⟩
  · rintro i ⟨hw, u, v, pu, pv, hk⟩
    refine ⟨(u, v), verify_iff.mpr ⟨hw, pu, pv, hk⟩, ?_⟩
    have len {l t : List ℕ} (p : l.Perm t) : (bitEncode l).length = (bitEncode t).length :=
      ((p.map bitEncode).map delimit).flatten.length_eq
    simp only [Polynomial.eval_X, PolyRaw.encode_prod, List.length_append, length_delimit,
      len pu, len pv]
    omega

end MetaMathlibExt.Complexity.NPComplete.BipartiteCrossingNumber
