/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MacroDataCompressionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.InternalMacroDataCompressionFixedPointerCost
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import MathlibExt.Computability.TuringMachine.Composition

/-!
# Internal macro data compression belongs to NP

We use the uniform chunk verifier from `InternalMacroDataCompressionFixedPointerCost`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.InternalMacroDataCompression

open ExternalMacroDataCompression (ExternalMacroDataCompressionInstance WellFormed)

open Classical in
/-- INTERNAL MACRO DATA COMPRESSION as a decision problem over bitstrings. -/
noncomputable def internalMacroDataCompressionDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := ExternalMacroDataCompressionInstance) x with
  | some i => decide (WellFormed i ∧ InternalMacroDataCompressionFeasible i)
  | none => false

open InternalMacroDataCompressionFixedPointerCost
open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyEncode)
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open Computability (decodeNat)

/-- **INTERNAL MACRO DATA COMPRESSION belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem internalMacroDataCompression_mem_NP :
    internalMacroDataCompressionDec ∈ Cslib.Complexity.NP := by
  classical
  have hc : PolyCanonical ExternalMacroDataCompressionInstance :=
    polyCanonical_prod polyCanonical_nat (polyCanonical_prod (polyCanonical_list polyCanonical_nat)
      (polyCanonical_prod polyCanonical_nat polyCanonical_nat))
  have hd : PolyDecodable ExternalMacroDataCompressionInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod (polyDecodable_list polyDecodable_nat)
      (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
  -- A zero budget rejects failed parses and zero costs while keeping the cost positive.
  let reject : ℕ × InternalMacroDataCompressionFixedPointerCostInstance := (1, 0, [], 0)
  let pack := fun i : ExternalMacroDataCompressionInstance =>
    if 0 < i.2.2.1 then (i.2.2.1, i.1, i.2.1, i.2.2.2) else reject
  let parse := fun x => (bitDecode x).elim reject pack
  have hp : PolyRaw parse := PolyRaw.of_bits
    (PolyRaw.decodeElim hc hd (g := pack) (by unfold pack; fun_prop) reject)
  have spec (x) : 0 < (parse x).1 ∧ internalMacroDataCompressionDec x =
      internalMacroDataCompressionFixedPointerCostDec (decodeNat (bitEncode (parse x).1))
        (bitEncode (parse x).2) := by
    cases hx : bitDecode (α := ExternalMacroDataCompressionInstance) x with
    | none =>
      simp [parse, hx, reject, internalMacroDataCompressionDec,
        internalMacroDataCompressionFixedPointerCostDec, WellFormed, withCost]
    | some i =>
      by_cases hh : 0 < i.2.2.1 <;>
        simp [parse, hx, pack, hh, reject, internalMacroDataCompressionDec,
          internalMacroDataCompressionFixedPointerCostDec, WellFormed, withCost]
  rw [funext fun x => (spec x).2]
  exact mem_NP_of_polyTime_cost ((hp.comp PolyRaw.fst).isPolyTime.comp polyEncode)
    ((hp.comp PolyRaw.snd).isPolyTime.comp polyEncode) (fun x _ _ => by simpa using (spec x).1)

end MetaMathlibExt.Complexity.NPComplete.InternalMacroDataCompression
