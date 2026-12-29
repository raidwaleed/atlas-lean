/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.FourBitField

namespace MathlibExt.LinearAlgebra.PackedElimination

example : Scalar.decode 2 ^ 4 = Scalar.decode 2 + 1 := by decide +kernel

example : Scalar.decode 11 * Scalar.decode 5 = 1 := by decide +kernel

example : (Scalar.decode 7 ^ 8) ^ 2 = Scalar.decode 7 := Scalar.sqrt_sq _

end MathlibExt.LinearAlgebra.PackedElimination
