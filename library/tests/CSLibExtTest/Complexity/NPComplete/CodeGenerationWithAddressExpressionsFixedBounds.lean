/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.CodeGenerationWithAddressExpressionsFixedBounds
import CSLibExt.Complexity.NPComplete.CodeGenerationWithAddressExpressionsFixedBoundsMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness
import CSLibExt.Computability.Complexity.Karp.ThreeSatComplete

/-! # Tests of the SAT reduction to CODE GENERATION WITH ADDRESS EXPRESSIONS, B = 128, C = 127 -/

namespace MetaMathlibExt.Complexity.NPComplete.CodeGenerationWithAddressExpressionsFixedBounds

open Cslib.Complexity

example : PolyManyOneRed Cslib.CookLevin.satDec
    codeGenerationWithAddressExpressionsFixedBoundsDec :=
  satDec_polyManyOneRed_codeGenerationWithAddressExpressionsFixedBounds

-- The reduction composes with the reduction from 3SAT to SAT.
example : PolyManyOneRed Karp.sat3Dec codeGenerationWithAddressExpressionsFixedBoundsDec :=
  (CookLevin.Hardness.satDec_npHard _ Karp.sat3Dec_npComplete.1).trans
    satDec_polyManyOneRed_codeGenerationWithAddressExpressionsFixedBounds

-- Every problem in NP reduces to the fixed-bound problem.
theorem codeGenerationWithAddressExpressionsFixedBounds_npHard :
    NPHard codeGenerationWithAddressExpressionsFixedBoundsDec :=
  NPHard.of_polyManyOneRed (fun A hA => CookLevin.Hardness.satDec_npHard A hA)
    satDec_polyManyOneRed_codeGenerationWithAddressExpressionsFixedBounds

-- With NP membership, the fixed-bound problem is NP-complete.
example : NPComplete codeGenerationWithAddressExpressionsFixedBoundsDec :=
  NPComplete.mk codeGenerationWithAddressExpressionsFixedBounds_mem_NP
    codeGenerationWithAddressExpressionsFixedBounds_npHard

end MetaMathlibExt.Complexity.NPComplete.CodeGenerationWithAddressExpressionsFixedBounds
