/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.RegisterSufficiencyDefs
import CSLibExt.Complexity.NPComplete.RegisterSufficiencyOutDegreeTwoHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Composition

/-!
# REGISTER SUFFICIENCY from its restriction to out-degree at most two

Compose the SAT reduction for the restricted problem with a check on the decoded arc list.
Keep the instance if every tail occurs at most twice, and use register bound zero on a failed
check or decoding error. The remaining well-formedness tests and the computation predicate
are shared by the two decision problems.

Source: M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), problem [PO1] (not read; unverified); R. Sethi,
*Complete register allocation problems*, SIAM Journal on Computing 4 (1975), 226–248
(not read; unverified).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.RegisterSufficiency

open BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open RegisterSufficiencyOutDegreeTwo (registerSufficiencyOutDegreeTwoDec
  satDec_polyManyOneRed_registerSufficiencyOutDegreeTwo)

private def boundedTails (xs : List (ℕ × ℕ)) : Bool :=
  xs.all fun a => decide ((xs.filter fun b => b.1 = a.1).length < 3)

private theorem boundedTails_iff (xs : List (ℕ × ℕ)) :
    boundedTails xs = true ↔ ∀ a ∈ xs, xs.countP (fun b => b.1 = a.1) ≤ 2 := by
  simp only [boundedTails, List.all_eq_true, decide_eq_true_eq, List.countP_eq_length_filter,
    Nat.lt_succ_iff]

private def reject : RegisterSufficiencyInstance := (0, [], 0)

private def forgetBound (i : RegisterSufficiencyInstance) : RegisterSufficiencyInstance :=
  if boundedTails i.2.1 then i else reject

private theorem polyForgetBound : PolyRaw forgetBound := by
  have ht : PolyRaw (fun i : RegisterSufficiencyInstance => boundedTails i.2.1) := by
    unfold boundedTails
    fun_prop
  exact PolyRaw.ite ht PolyRaw.id (PolyRaw.const reject)

private theorem forgetBound_reduction :
    Cslib.Complexity.PolyManyOneRed registerSufficiencyOutDegreeTwoDec registerSufficiencyDec := by
  have hc := polyCanonical_prod polyCanonical_nat (polyCanonical_prod
    (polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat)) polyCanonical_nat)
  have hd := polyDecodable_prod polyDecodable_nat (polyDecodable_prod
    (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)) polyDecodable_nat)
  have h := PolyRaw.decodeElim hc hd polyForgetBound reject
  refine ⟨_, h.comp KeyTheorems.PHCollapse.polyEncode, fun x => ?_⟩
  have hr : ¬ WellFormed reject := by simp [WellFormed, reject]
  have read (i : RegisterSufficiencyInstance) :
      registerSufficiencyDec (bitEncode i) = true ↔
        WellFormed i ∧ RegisterSufficiencyFeasible i := by
    simp [registerSufficiencyDec]
  rw [Bool.eq_iff_iff, Function.comp_apply, read]
  unfold registerSufficiencyOutDegreeTwoDec
  cases hx : bitDecode (α := RegisterSufficiencyInstance) x with
  | none => simp [hr]
  | some i =>
    simp only [Option.elim_some, decide_eq_true_eq]
    rw [RegisterSufficiencyOutDegreeTwo.WellFormed, ← boundedTails_iff]
    by_cases hdeg : boundedTails i.2.1 = true <;> simp [forgetBound, hdeg, hr]

/-- **SAT reduces to REGISTER SUFFICIENCY.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [PO1]; Sethi (1975). -/
public theorem satDec_polyManyOneRed_registerSufficiency :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec registerSufficiencyDec :=
  satDec_polyManyOneRed_registerSufficiencyOutDegreeTwo.trans forgetBound_reduction

end MetaMathlibExt.Complexity.NPComplete.RegisterSufficiency
