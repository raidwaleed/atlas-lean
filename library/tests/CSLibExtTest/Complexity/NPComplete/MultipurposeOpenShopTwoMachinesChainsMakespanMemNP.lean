/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.MultipurposeOpenShopTwoMachinesChainsMakespanMemNP

/-! # Boundary cases for the two-machine open-shop verifier -/

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeOpenShopTwoMachinesChainsMakespan

example : multipurposeOpenShopTwoMachinesChainsMakespanDec ∈ Cslib.Complexity.NP :=
  multipurposeOpenShopTwoMachinesChainsMakespan_mem_NP

-- Touching endpoints are allowed, including on a chain on the same machine.
example : check ((2, [[0, 1]], [[2], [1]], 3), [(0, 1)]) ([0, 1], [[(0, 0)], [(0, 2)]]) := by
  decide

-- An empty interval can lie strictly inside an occupied interval.
example : check ((2, [[0]], [[0], [3]], 3), []) ([], [[(0, 1)], [(0, 0)]]) := by
  decide

-- The chain is binding even on different machines: without its arc the schedule passes.
example : ¬ check ((2, [[0, 1]], [[2], [2]], 3), [(0, 1)]) ([0, 1], [[(0, 0)], [(1, 1)]]) := by
  decide

example : check ((2, [[0, 1]], [[2], [2]], 3), []) ([0, 1], [[(0, 0)], [(1, 1)]]) := by
  decide

-- Repeating an arc fails the check, despite increasing ranks.
example : ¬ arcsOk 2 [0, 1] [(0, 1), (0, 1)] := by
  decide

-- Zero processing times do not allow a directed cycle.
example : ¬ arcsOk 2 [0, 1] [(0, 1), (1, 0)] := by
  decide

-- Machine lists are compared as sets, not as encodings or sequences.
example : ¬ check ((2, [[0, 1], [1, 0, 1]], [], 0), []) ([], []) := by
  decide

-- Two operations of one job cannot overlap, even on different machines.
example : ¬ check ((2, [[0], [1]], [[2, 1]], 3), []) ([], [[(0, 0), (1, 1)]]) := by
  decide

end MetaMathlibExt.Complexity.NPComplete.MultipurposeOpenShopTwoMachinesChainsMakespan
