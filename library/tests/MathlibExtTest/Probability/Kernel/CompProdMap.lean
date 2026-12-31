/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.Kernel.CompProdMap

/-!
# Tests for a composition product pushed forward along a map of its first coordinate

The examples assume the real numbers and the Markov kernels they state; every other hypothesis is
proved.

* Starting from the point mass at $x$ and shifting the first coordinate by $1$ gives the
  composition product of the point mass at $x + 1$ with the kernel.
* Swapping the coordinates of the first factor, from the point mass at $(a, b)$, gives the point
  mass at $(b, a)$ followed by the kernel read through the swap.
-/

open MeasureTheory ProbabilityTheory

namespace MathlibExtTest.Probability.Kernel.CompProdMap

/-- Shifting the first coordinate of a composition product started at a point mass, for a Markov
kernel on the real line. -/
example (x : ℝ) (κ : Kernel ℝ ℝ) [IsMarkovKernel κ] :
    (Measure.dirac x ⊗ₘ κ.comap (· + 1) (measurable_add_const 1)).map (Prod.map (· + 1) id) =
      Measure.dirac (x + 1) ⊗ₘ κ := by
  rw [Measure.map_prodMap_compProd_comap _ (measurable_add_const 1),
    Measure.map_dirac' (measurable_add_const (1 : ℝ))]

/-- Swapping the coordinates of the first factor of a composition product started at a point mass,
for a Markov kernel from the plane to the real line. -/
example (a b : ℝ) (κ : Kernel (ℝ × ℝ) ℝ) [IsMarkovKernel κ] :
    (Measure.dirac (a, b) ⊗ₘ κ).map (Prod.map Prod.swap id) =
      Measure.dirac (b, a) ⊗ₘ κ.comap Prod.swap measurable_swap := by
  rw [Measure.map_prodMap_compProd_of_leftInverse _ measurable_swap measurable_swap
    Prod.swap_leftInverse,
    Measure.map_dirac' measurable_swap, Prod.swap_prod_mk]

end MathlibExtTest.Probability.Kernel.CompProdMap
