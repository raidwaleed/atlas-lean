/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.RCPSPMemNP

/-! Tests of the RCPSP certificate check. -/

namespace MetaMathlibExt.Complexity.NPComplete.RCPSP

example : rcpspDec ∈ Cslib.Complexity.NP := rcpsp_mem_NP

-- Jobs can touch at an endpoint. The order is the reverse of their input order.
example : check ([(1, 3), (2, 2)], [(1, 0)], 3, 3) ([1, 0], [2, 0]) = true := by decide

-- Both jobs are active at the second start, where they overload the resource.
example : check ([(2, 2), (1, 2)], [], 3, 2) ([0, 1], [0, 1]) = false := by decide

-- A zero-duration job at the deadline needs no resource.
example : check ([(0, 7)], [], 0, 0) ([0], [0]) = true := by decide

-- Repetition would let the verifier skip a job if it checked only the order length.
example : check ([(0, 0), (0, 0)], [], 0, 0) ([0, 0], [0, 0]) = false := by decide

end MetaMathlibExt.Complexity.NPComplete.RCPSP
