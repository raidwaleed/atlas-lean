/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SubsetProductDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.Karp.SubsetSumVerify
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# SUBSET PRODUCT belongs to NP

A certificate is a choice mask, as in the SUBSET-SUM verifier: number `i` of the instance is chosen
when entry `i` of the mask is `true`, and missing entries count as `false`. The verifier checks that
every number of the instance is positive and that the product of the chosen numbers is the target.
A yes-instance has an accepted mask with one entry per number; the encoding of that mask is at most
three times as long as the canonical encoding of the instance.
-/

namespace MetaMathlibExt.Complexity.NPComplete.SubsetProduct

open MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.Karp.SSVerify (pick pick_sublist exists_pick)
open Cslib.Complexity.PolynomialEncoding FrameLoop

-- The check of the mask `z.2` against the decoded instance `z.1`.
private def check (z : SubsetProductInstance × List Bool) : Bool :=
  z.1.1.all (fun a => decide (0 < a)) && decide ((pick z.1.1 z.2).prod = z.1.2)

-- The numbers chosen by a mask, as a list program covered by the `PolyRaw` rules.
private theorem pick_eq (as : List ℕ) (w : List Bool) :
    pick as w = ((as.zip w).filter (·.2)).map (·.1) := by
  induction as generalizing w with
  | nil => rfl
  | cons a as ih => rcases w with _ | ⟨_ | _, w⟩ <;> simp [pick, ih]

attribute [local fun_prop] PolyRaw.listProd PolyRaw.zip in
private theorem polyCheck : PolyRaw check := by
  unfold check
  simp only [pick_eq]
  fun_prop

private theorem check_iff {i : SubsetProductInstance} {w : List Bool} :
    check (i, w) = true ↔ WellFormed i ∧ (pick i.1 w).prod = i.2 := by
  simp [check, WellFormed]

/-- **SUBSET PRODUCT belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem subsetProduct_mem_NP :
    subsetProductDec ∈ Cslib.Complexity.NP := by
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ SubsetProductFeasible i)
    (polyCanonical_prod (polyCanonical_list polyCanonical_nat) polyCanonical_nat)
    (polyDecodable_prod (polyDecodable_list polyDecodable_nat) polyDecodable_nat)
    (polyCanonical_list polyCanonical_bool) (polyDecodable_list polyDecodable_bool)
    (fun x => ?_) polyCheck
    (fun i w h => (check_iff.mp h).imp_right fun h => ⟨pick i.1 w, pick_sublist i.1 w, h⟩)
    (3 * Polynomial.X) ?_
  · cases hx : bitDecode (α := SubsetProductInstance) x <;> simp [subsetProductDec, hx]
  · rintro i ⟨hpos, l, hl, hprod⟩
    obtain ⟨w, hw, rfl⟩ := exists_pick hl
    refine ⟨w, check_iff.mpr ⟨hpos, hprod⟩, ?_⟩
    have h := (PolyRaw.length_le_encode_list i.1).trans (PolyRaw.length_encode_fst_le i)
    simpa [length_bitEncode_bits, hw] using h

end MetaMathlibExt.Complexity.NPComplete.SubsetProduct
