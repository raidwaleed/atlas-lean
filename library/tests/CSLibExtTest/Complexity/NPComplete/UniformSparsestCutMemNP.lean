/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Complexity.NPComplete.UniformSparsestCutMemNP

/-!
# UNIFORM SPARSEST CUT verifier tests
-/

namespace MetaMathlibExt.Complexity.NPComplete.UniformSparsestCut

example : uniformSparsestCutDec ∈ Cslib.Complexity.NP := uniformSparsestCut_mem_NP

-- Exactly at the threshold, with a repeated vertex in the certificate.
example : verify (3, [(0, 1)], 1, 2) [0, 0] = true := by decide

-- The same crossing edge now exceeds the threshold.
example : verify (3, [(0, 1)], 1, 3) [0] = false := by decide

-- A singleton isolated vertex works even for a large binary vertex bound.
example : verify (2 ^ 80, [], 1, 7) [1] = true := by decide

-- Duplicating an edge, in either orientation, invalidates the input.
example : verify (3, [(0, 1), (0, 1)], 1, 1) [2] = false := by decide
example : verify (3, [(0, 1), (1, 0)], 1, 1) [2] = false := by decide

-- Even with no crossing edges, the side must be a nonempty proper subset of the vertices.
example : verify (2, [], 1, 1) [] = false := by decide
example : verify (2, [], 1, 1) [0, 1] = false := by decide
example : verify (2, [], 1, 1) [2] = false := by decide

example : uniformSparsestCutDec [] = false := rfl

end MetaMathlibExt.Complexity.NPComplete.UniformSparsestCut
