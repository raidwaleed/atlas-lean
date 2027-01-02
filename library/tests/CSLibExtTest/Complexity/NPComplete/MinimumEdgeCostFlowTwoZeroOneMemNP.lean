/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.MinimumEdgeCostFlowTwoZeroOneMemNP

/-!
# Certificates for minimum edge-cost flow with capacities 2 and prices 0/1
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumEdgeCostFlowTwoZeroOne

private def path : Input := (1000000, [(3, 5, 2, 1), (5, 8, 2, 0)], 3, 8, 2, 1)

private def witness : Cert := [(3, 5), (3, 5), (5, 8), (5, 8)]

-- Sending two units along the first arc incurs its price only once.
example : check path witness := by decide

-- Both arcs carry flow, so changing both prices to one exceeds the budget.
example : ¬ check (1000000, [(3, 5, 2, 1), (5, 8, 2, 1)], 3, 8, 2, 1) witness := by decide

-- The demand at the sink is met, but the witness creates a unit at vertex 5.
example : ¬ check path [(3, 5), (5, 8), (5, 8)] := by decide

-- One unit is conserved but does not meet the demand of two.
example : ¬ check path [(3, 5), (5, 8)] := by decide

-- Three units exceed the capacity of both arcs.
example : ¬ check path [(3, 5), (3, 5), (3, 5), (5, 8), (5, 8), (5, 8)] := by decide

-- A pair that is not an input arc cannot carry flow.
example : ¬ check path [(3, 8), (3, 8)] := by decide

end MetaMathlibExt.Complexity.NPComplete.MinimumEdgeCostFlowTwoZeroOne
