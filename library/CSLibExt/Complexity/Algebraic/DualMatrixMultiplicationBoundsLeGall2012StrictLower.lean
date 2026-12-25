/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Algebraic.DualMatrixMultiplicationBoundsLeGallUrrutia2018Lower

/-!
# Le Gall's 2012 bound on the dual exponent

Over every field the dual matrix multiplication exponent of the arithmetic-circuit model
exceeds `0.30298`, since the Le Gall–Urrutia bound makes it at least `0.31389`.
-/

set_option autoImplicit false

namespace Cslib.Complexity.Algebraic.DualMatrixMultiplicationBoundsWanted

universe u

/-- **Le Gall's 2012 bound on the dual exponent.** For every field $F$, the dual matrix
multiplication exponent $\alpha(F)$ of the arithmetic-circuit model satisfies
$\alpha(F) > 0.30298$.

Source: C15b/LG2012 abstract, Le Gall's 2012 improvement is strict. -/
public theorem leGall2012StrictLower :
    ∀ (F : Type u) [Field F], ENNReal.ofReal ((30298 : ℝ) / 100000) < dualCircuitExponent F := by
  intro F _
  exact lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by norm_num))
    (leGallUrrutia2018Lower F)

end Cslib.Complexity.Algebraic.DualMatrixMultiplicationBoundsWanted
