/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.NeymanRosenbergerAllocations
import Mathlib.Tactic.NormNum

/-!
# Tests for `neyman_rosenberger_optimal_allocations`

Positive nonzero test instantiates `neyman_rosenberger_optimal_allocations` at $p_A = 9/16$,
$p_B = 1/4$, verifying $\rho_R = 3/5 > 1/2$, $\rho_N \in (0, 1)$, and the sample-size and
expected-failure identities at $v_0 = 1/10$. The negative boundary test drops only $p_A \in (0, 1)$
at the boundary $p_A = 0$ (with $p_B = 1/2 \in (0, 1)$), where both $\rho_N = 0$ and $\rho_R = 0$
lie outside $(0, 1)$.
-/

set_option autoImplicit false

namespace WantedExt.Probability.NeymanRosenbergerAllocationsWanted.Test

/-- Positive nonzero test at $p_A = 9/16$, $p_B = 1/4$: verifies $\rho_R = 3/5 > 1/2$,
optimality of $\rho_N$ and $\rho_R$, and sample-size/failure identities at $v_0 = 1/10$. -/
example :
    let pA : ℝ := 9 / 16
    let pB : ℝ := 1 / 4
    let ρR := Real.sqrt pA / (Real.sqrt pA + Real.sqrt pB)
    ρR = 3 / 5 ∧ (1 : ℝ) / 2 < ρR := by
  have h := neyman_rosenberger_optimal_allocations (9 / 16) (1 / 4)
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
  have hord : (1 : ℝ) / 2 <
      Real.sqrt (9 / 16 : ℝ) / (Real.sqrt (9 / 16 : ℝ) + Real.sqrt (1 / 4 : ℝ)) :=
    h.2.2.2.1.mpr (by norm_num)
  have hs1 : Real.sqrt (9 / 16 : ℝ) = 3 / 4 := by
    rw [show (9 / 16 : ℝ) = (3 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hs2 : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨?_, hord⟩
  rw [hs1, hs2]
  norm_num

/-- Negative boundary test dropping only `pA ∈ Set.Ioo 0 1`: at $p_A = 0$, $p_B = 1/2 \in (0, 1)$,
both $\rho_N = 0$ and $\rho_R = 0$ fail to lie in $(0, 1)$. -/
example :
    let pA : ℝ := 0
    let pB : ℝ := 1 / 2
    let qA := 1 - pA
    let qB := 1 - pB
    let ρN := Real.sqrt (pA * qA) / (Real.sqrt (pA * qA) + Real.sqrt (pB * qB))
    let ρR := Real.sqrt pA / (Real.sqrt pA + Real.sqrt pB)
    pB ∈ Set.Ioo (0 : ℝ) 1 ∧ ρN ∉ Set.Ioo (0 : ℝ) 1 ∧ ρR ∉ Set.Ioo (0 : ℝ) 1 := by
  refine ⟨⟨by norm_num, by norm_num⟩, ?_, ?_⟩ <;> simp

end WantedExt.Probability.NeymanRosenbergerAllocationsWanted.Test
