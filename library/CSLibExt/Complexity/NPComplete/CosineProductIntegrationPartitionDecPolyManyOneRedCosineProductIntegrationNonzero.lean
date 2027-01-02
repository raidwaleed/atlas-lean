/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.Complexity.Karp.Partition
public import CSLibExt.Complexity.NPComplete.CosineProductIntegrationDefs
import CSLibExt.Complexity.NPComplete.CosineProductIntegrationMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Composition

/-!
# A polynomial-time many-one reduction from PARTITION to COSINE PRODUCT INTEGRATION (nonzero form)

The polynomial-time many-one reduction is a map on bit strings. A bit string that decodes as a
PARTITION instance, a list `(a₁, …, aₙ)` of natural numbers, is mapped to the encoding of the list
of encoded integers `((a₁, 0), …, (aₙ, 0))`, which is well formed. A bit string that does not decode
is mapped to the encoding of `[(1, 1)]`, which is not well formed, so both answers are no.

For a decoded list, the integral `∫₀^{2π} ∏ⱼ cos(aⱼ θ) dθ` of the image is nonzero exactly when
some sublist of `(a₁, …, aₙ)` has twice its sum equal to the total sum, by
`cosineProductIntegrationNonzeroFeasible_iff` of
`CSLibExt.Complexity.NPComplete.CosineProductIntegrationMemNP`, since `|aⱼ - 0| = aⱼ`; that is
the PARTITION question. The map is a list map on the decoded instance, so it runs in
polynomial time.

## References

* M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
  NP-Completeness*, W. H. Freeman (1979), problem [AN14] (not read; unverified).
* D. A. Plaisted, *Some polynomial and integer divisibility problems are NP-hard*, Proc. 17th
  Annual Symposium on Foundations of Computer Science (1976), 264–267 (not read; unverified).
-/

namespace MetaMathlibExt.Complexity.NPComplete.CosineProductIntegration

open BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

-- A fixed no-instance: `(1, 1)` has both parts nonzero, so it is not well formed.
private def rejected : CosineProductIntegrationInstance := [(1, 1)]

-- Each natural number `a` becomes the encoded integer `(a, 0)`.
private def toPairs (a : List ℕ) : CosineProductIntegrationInstance := a.map fun x => (x, 0)

private theorem polyToPairs : PolyRaw toPairs :=
  PolyRaw.listMap (f := fun (_ : List ℕ) (x : ℕ) => (x, (0 : ℕ))) PolyRaw.id
    (PolyRaw.pair PolyRaw.snd (PolyRaw.const 0))

private theorem toPairs_correct (a : List ℕ) :
    (WellFormed (toPairs a) ∧ CosineProductIntegrationNonzeroFeasible (toPairs a)) ↔
      Partition.PartitionFeasible a := by
  have hw : WellFormed (toPairs a) := by
    intro p hp
    obtain ⟨x, -, rfl⟩ := List.mem_map.mp hp
    exact Or.inr rfl
  have hm : ((toPairs a).map fun p => (intOf p).natAbs) = a := by
    simp [toPairs, intOf, Function.comp_def]
  rw [cosineProductIntegrationNonzeroFeasible_iff, hm]
  exact ⟨fun h => h.2, fun h => ⟨hw, h⟩⟩

/-- **PARTITION reduces to COSINE PRODUCT INTEGRATION (nonzero form).** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [AN14] (the `= 0` form); Plaisted
(1976); Karp (1972); Rass (2017). -/
public theorem partitionDec_polyManyOneRed_cosineProductIntegrationNonzero :
    Cslib.Complexity.PolyManyOneRed
      MetaMathlibExt.Complexity.NPComplete.Partition.partitionDec cosineProductIntegrationNonzeroDec
    := by
  have hc := polyCanonical_list polyCanonical_nat
  have hd := polyDecodable_list polyDecodable_nat
  have h := PolyRaw.decodeElim hc hd polyToPairs rejected
  refine ⟨_, h.comp KeyTheorems.PHCollapse.polyEncode, fun x => ?_⟩
  have cos_iff (j : CosineProductIntegrationInstance) :
      cosineProductIntegrationNonzeroDec (bitEncode j) = true ↔
        WellFormed j ∧ CosineProductIntegrationNonzeroFeasible j := by
    simp [cosineProductIntegrationNonzeroDec]
  rw [Bool.eq_iff_iff, Function.comp_apply, cos_iff]
  unfold Partition.partitionDec
  cases hx : bitDecode (α := Partition.PartitionInstance) x with
  | none =>
    simp only [Option.elim_none, Bool.false_eq_true, false_iff, not_and]
    intro hw
    exact absurd (hw (1, 1) (by simp [rejected])) (by simp)
  | some a =>
    simp only [Option.elim_some, decide_eq_true_eq]
    exact (toPairs_correct a).symm

end MetaMathlibExt.Complexity.NPComplete.CosineProductIntegration
