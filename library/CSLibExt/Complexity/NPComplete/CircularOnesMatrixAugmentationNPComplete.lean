/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CircularOnesMatrixAugmentationCircularOnesMatrixAugmentationMemNP
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.CircularOnesMatrixAugmentationSatDecPolyManyOneRedCircularOnesMatrixAugmentation
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# CIRCULAR ONES MATRIX AUGMENTATION is NP-complete

CIRCULAR ONES MATRIX AUGMENTATION belongs to NP (`circularOnesMatrixAugmentation_mem_NP`), and SAT,
which is NP-complete, reduces to it (`satDec_polyManyOneRed_circularOnesMatrixAugmentation`).

## References

* M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
  NP-Completeness*, W. H. Freeman (1979), problem [SR16] CONSECUTIVE ONES MATRIX AUGMENTATION,
  pp. 229-230, comment (not read; unverified).
-/

namespace MetaMathlibExt.Complexity.NPComplete.CircularOnesMatrixAugmentation

/-- **CIRCULAR ONES MATRIX AUGMENTATION is NP-complete.** The decision problem belongs to NP, and
every decision problem in NP has a polynomial-time many-one reduction to it.

Source: M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), problem [SR16] CONSECUTIVE ONES MATRIX AUGMENTATION,
pp. 229-230, comment (not read; unverified). -/
public theorem circularOnesMatrixAugmentation_npComplete :
    Cslib.Complexity.NPComplete circularOnesMatrixAugmentationDec :=
  .mk circularOnesMatrixAugmentation_mem_NP
    (.of_polyManyOneRed Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_circularOnesMatrixAugmentation)

end MetaMathlibExt.Complexity.NPComplete.CircularOnesMatrixAugmentation
