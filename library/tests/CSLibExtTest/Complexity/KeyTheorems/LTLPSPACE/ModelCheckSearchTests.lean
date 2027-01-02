/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.KeyTheorems.LTLPSPACE.ModelCheckSearch

/-! Tests for one query to LTL model checking: the complement of the problem. -/

namespace CSLibExtTest.Complexity.KeyTheorems.LTLPSPACEComplete

open MetaMathlibExt.Complexity.KeyTheorems.LTLPSPACEComplete
open Cslib.Complexity.Classes Cslib.Complexity.PolynomialEncoding

example : (fun x => !ltlModelCheckDec x) ∈ PSPACE :=
  mem_PSPACE_of_modelCheck (g := fun q => !q.2) .id (.boolOp (fun b _ => !b) .snd .snd)
    fun _ => rfl

end CSLibExtTest.Complexity.KeyTheorems.LTLPSPACEComplete
