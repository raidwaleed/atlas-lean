/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Karp.Clique
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.SetPackingDefs
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# SET PACKING belongs to NP

This module proves `setPacking_mem_NP`: the decision problem `setPackingDec` belongs to
`Cslib.Complexity.NP`.

A certificate is a list `c` of subsets. The check asks that the instance is well formed, that the
entries of `c` are distinct members of the list `C` of subsets, that there are at least `K` of
them, and that any two different ones have no element in common. A passing certificate is a
rearrangement of a sublist of `C`, which is the packing. Conversely, a packing of a well-formed
instance is itself a passing certificate; as a sublist of `C`, its encoding is no longer than that
of the instance.

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), p. 221, problem [SP3] SET PACKING.
-/

namespace MetaMathlibExt.Complexity.NPComplete.SetPacking

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

/-- The certificate `c` lists at least `K` distinct members of `C`, any two different ones
disjoint, and the instance `i = (n, C, K)` is well formed. -/
private def Check (i : SetPackingInstance) (c : List (List ℕ)) : Prop :=
  WellFormed i ∧ c.Nodup ∧ (∀ s ∈ c, s ∈ i.2.1) ∧ i.2.2 ≤ c.length ∧
    ∀ s ∈ c, ∀ t ∈ c, s = t ∨ ∀ x ∈ s, x ∉ t

private instance instDecidableCheck (i : SetPackingInstance) (c : List (List ℕ)) :
    Decidable (Check i c) := by
  unfold Check WellFormed
  infer_instance

/-- **Soundness.** A passing certificate gives a well-formed feasible instance. -/
private theorem sound {i : SetPackingInstance} {c : List (List ℕ)} (h : Check i c) :
    WellFormed i ∧ SetPackingFeasible i := by
  obtain ⟨hw, hnd, hC, hK, hd⟩ := h
  obtain ⟨sub, hp, hsub⟩ := hnd.subperm hC
  exact ⟨hw, sub, hsub, hp.nodup_iff.mpr hnd, hp.length_eq ▸ hK, fun s hs t ht hne =>
    (hd s (hp.subset hs) t (hp.subset ht)).resolve_left hne⟩

attribute [local fun_prop] PolyRaw.le in
private theorem polyCheck : PolyRaw fun q : SetPackingInstance × List (List ℕ) =>
    decide (Check q.1 q.2) := by
  simp only [Check, WellFormed, ← List.dedup_eq_self, Bool.decide_and, Bool.decide_or, decide_not,
    List.decide_forall_mem]
  fun_prop

/-- **SET PACKING belongs to NP.** A yes-instance has a polynomially bounded certificate checkable
in polynomial time. -/
public theorem setPacking_mem_NP :
    setPackingDec ∈ Cslib.Complexity.NP
    := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  refine mem_NP_of_polyRaw (α := SetPackingInstance) (β := List (List ℕ))
    (polyCanonical_prod cn (polyCanonical_prod (polyCanonical_list (polyCanonical_list cn)) cn))
    (polyDecodable_prod dn (polyDecodable_prod (polyDecodable_list (polyDecodable_list dn)) dn))
    (polyCanonical_list (polyCanonical_list cn)) (polyDecodable_list (polyDecodable_list dn))
    (P := fun i => WellFormed i ∧ SetPackingFeasible i) (fun x => ?_) polyCheck
    (fun _ _ h => sound (of_decide_eq_true h)) Polynomial.X ?_
  · cases h : bitDecode (α := SetPackingInstance) x <;> simp [setPackingDec, h]
  · rintro i ⟨hw, sub, hsub, hnd, hK, hd⟩
    refine ⟨sub, decide_eq_true ⟨hw, hnd, fun s hs => hsub.subset hs, hK, fun s hs t ht =>
      or_iff_not_imp_left.mpr (hd s hs t ht)⟩, ?_⟩
    have := Cslib.Complexity.PolyTimeKit.length_bitEncode_sublist hsub
    simp only [Polynomial.eval_X, PolyRaw.encode_prod, List.length_append, length_delimit]
    omega

end MetaMathlibExt.Complexity.NPComplete.SetPacking
