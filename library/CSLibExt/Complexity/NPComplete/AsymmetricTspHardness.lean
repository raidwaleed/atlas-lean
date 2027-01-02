/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.AsymmetricTspDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.TspHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import MathlibExt.Computability.TuringMachine.Composition

/-!
# SAT reduces to TRAVELING SALESPERSON (ASYMMETRIC)

The reduction goes through the symmetric traveling salesperson problem, to which SAT reduces by
`Tsp.satDec_polyManyOneRed_tsp`. Both problems have the same instances `(n, w, B)`, with the number
`n` of cities, the weight matrix `w` and the bound `B`, and ask the same question. An instance is
well formed for the symmetric problem if and only if it is well formed for the asymmetric one and
`w` is symmetric (`wellFormed_iff`).

So the reduction keeps a decoded instance if `w (a, b) = w (b, a)` for all `a` and `b` below the
number of rows of `w`, where a missing entry counts as `0`. Every other decoded instance, and a
bitstring that does not decode to an instance, become `(0, [], 0)`, which has no city and is
malformed.

Source: M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979) (not read; unverified). The proof is derived here.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.AsymmetricTsp

open BitstringEncoding ComplexityTheory
open Cslib.Complexity Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Tsp (tspDec)

/-- The malformed instance with no city. -/
private def rejected : AsymmetricTspInstance := (0, [], 0)

/-- The test that the entries `(a, b)` and `(b, a)` of the matrix agree for all `a` and `b` below
the number of its rows, where a missing entry counts as `0`. -/
private def symmetric (i : AsymmetricTspInstance) : Bool :=
  (List.range i.2.1.length).all fun a => (List.range i.2.1.length).all fun b =>
    decide ((i.2.1.getD a []).getD b 0 = (i.2.1.getD b []).getD a 0)

/-- The instance `i` itself if it passes the test `symmetric`, and `rejected` otherwise. -/
private def restrict (i : AsymmetricTspInstance) : AsymmetricTspInstance :=
  if symmetric i then i else rejected

private theorem polyRestrict : PolyRaw restrict := by
  unfold restrict symmetric
  refine PolyRaw.ite ?_ PolyRaw.id (PolyRaw.const rejected)
  fun_prop

private theorem not_wellFormed_rejected : ¬ WellFormed rejected := fun h => lt_irrefl 0 h.1

/-- An instance is well formed for the symmetric problem if and only if it is well formed for the
asymmetric problem and passes the test `symmetric`. -/
private theorem wellFormed_iff (i : AsymmetricTspInstance) :
    Tsp.WellFormed i ↔ WellFormed i ∧ symmetric i = true := by
  simp only [symmetric, List.all_eq_true, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨hn, hl, hr, hs, hd⟩
    exact ⟨⟨hn, hl, hr, hd⟩, by rwa [hl]⟩
  · rintro ⟨⟨hn, hl, hr, hd⟩, hs⟩
    exact ⟨hn, hl, hr, by rwa [hl] at hs, hd⟩

private theorem symmetric_reduces : PolyManyOneRed tspDec asymmetricTspDec := by
  have hl := polyCanonical_list (polyCanonical_list polyCanonical_nat)
  have hm := polyDecodable_list (polyDecodable_list polyDecodable_nat)
  have h := PolyRaw.decodeElim
    (polyCanonical_prod polyCanonical_nat (polyCanonical_prod hl polyCanonical_nat))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod hm polyDecodable_nat))
    polyRestrict rejected
  refine ⟨_, h.comp KeyTheorems.PHCollapse.polyEncode, fun x => ?_⟩
  rw [Bool.eq_iff_iff, Function.comp_apply]
  unfold tspDec asymmetricTspDec
  rw [bitDecode_bitEncode]
  cases bitDecode (α := AsymmetricTspInstance) x with
  | none => simp [not_wellFormed_rejected]
  | some i =>
    classical
    change decide (_ ∧ _) = true ↔ decide (_ ∧ _) = true
    rw [decide_eq_true_iff, decide_eq_true_iff, Option.elim_some, wellFormed_iff, restrict]
    by_cases hs : symmetric i = true
    · simp only [hs, and_true, ite_true]
      exact Iff.rfl
    · simp [hs, not_wellFormed_rejected]

/-- **SAT reduces to TRAVELING SALESPERSON (ASYMMETRIC).** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: M. R. Garey and D. S. Johnson, *Computers and
Intractability* (1979), TRAVELING SALESPERSON PROBLEM (asymmetric). -/
public theorem satDec_polyManyOneRed_asymmetricTsp :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec asymmetricTspDec :=
  Tsp.satDec_polyManyOneRed_tsp.trans symmetric_reduces

end MetaMathlibExt.Complexity.NPComplete.AsymmetricTsp
