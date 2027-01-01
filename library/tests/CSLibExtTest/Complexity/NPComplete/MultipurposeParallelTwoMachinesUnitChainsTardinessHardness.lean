/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MultipurposeParallelTwoMachinesUnitChainsTardinessHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for the hardness of `PMPM2|chains; p_i=1|ΣT_i`

The reduction from SAT makes the scheduling problem NP-hard, and its instances have the same answers
as the formulas they come from.
-/

namespace CSLibExtTest.Complexity.NPComplete.MultipurposeParallelTwoMachinesUnitChainsTardiness

open Cslib.Complexity
open Cslib.CookLevin (CNF CNFSat encodeCNF)
open MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelTwoMachinesUnitChainsTardiness

-- Every language in NP reduces to the scheduling problem.
example : NPHard multipurposeParallelTwoMachinesUnitChainsTardinessDec :=
  .of_polyManyOneRed CookLevin.Hardness.satDec_npHard
    satDec_polyManyOneRed_multipurposeParallelTwoMachinesUnitChainsTardiness

-- One polynomial-time map turns satisfiable formulas into yes-instances and all others into
-- no-instances.
example : ∃ F : List Bool → List Bool, IsPolyTime F ∧ ∀ φ : CNF,
    multipurposeParallelTwoMachinesUnitChainsTardinessDec (F (encodeCNF φ)) = true ↔ CNFSat φ :=
  satDec_polyManyOneRed_multipurposeParallelTwoMachinesUnitChainsTardiness.imp fun _ h =>
    h.imp_right fun h φ => by rw [← h, DenseSAT.ToBinary.satDec_encodeCNF]

end CSLibExtTest.Complexity.NPComplete.MultipurposeParallelTwoMachinesUnitChainsTardiness
