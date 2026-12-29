/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicGeometry.PackedJets

namespace MathlibExt.LinearAlgebra.PackedElimination.Jets

example : points 0 0 = Scalar.decode 4 ∧ points 9 1 = Scalar.decode 15 := by decide +kernel

-- A degree-one polynomial has three candidate monomials.
example : (step 0 0 false 0 0 base base base (some [])).map List.length = some 3 := by
  decide +kernel

example : Covers 2 0 false (step 0 0 false 0 0 base base base (some [])) :=
  covers_step (by decide) covers_base covers_base covers_base covers_zero

end MathlibExt.LinearAlgebra.PackedElimination.Jets
