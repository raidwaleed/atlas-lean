/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Economics.Monopoly.ConstantElasticityDiscrimination
import Mathlib.Tactic

/-!
# Tests for discrimination with constant-elasticity demands

With marginal cost $c = 1$, unit scales and elasticities $\eta_w = 3 > \eta_s = 2$, the
discriminatory prices are $p_w^* = 3/2$ and $p_s^* = 2$. A uniform price satisfying the
first-order condition lies between them, and total output is higher under discrimination.
-/

namespace DomainsTest.Economics.Monopoly.ConstantElasticityDiscrimination

open Domains.Economics.Monopoly.ConstantElasticityDiscrimination

/-- With `c = 1`, unit scales and elasticities `3 > 2`, a uniform price satisfying the first-order
condition lies strictly between the discriminatory prices `3 / 2` and `2`, and total output at it,
`pbar ^ (-3) + pbar ^ (-2)`, is below the output `(2 / 3) ^ 3 + 1 / 4 = 59 / 108` under
discrimination. -/
example (pbar : ℝ) (hpbar : 0 < pbar)
    (hfoc : ((fun p : ℝ => p ^ (-3 : ℝ)) pbar +
        (pbar - 1) * deriv (fun p : ℝ => p ^ (-3 : ℝ)) pbar) +
      ((fun p : ℝ => p ^ (-2 : ℝ)) pbar +
        (pbar - 1) * deriv (fun p : ℝ => p ^ (-2 : ℝ)) pbar) = 0) :
    3 / 2 < pbar ∧ pbar < 2 ∧
      (pbar ^ 3)⁻¹ + (pbar ^ 2)⁻¹ < 59 / 108 := by
  obtain ⟨-, -, h1, h2, h3⟩ := discrimination_raises_output_of_constant_elasticity
    (c := 1) (A_w := 1) (A_s := 1) (η_w := 3) (η_s := 2)
    (q_w := fun p => p ^ (-3 : ℝ)) (q_s := fun p => p ^ (-2 : ℝ))
    one_pos one_pos one_pos (by norm_num) (by norm_num) (fun p _ => by simp)
    (fun p _ => by simp) hpbar hfoc
  norm_num at h1 h2 h3
  exact ⟨h1, h2, h3⟩

/-- In the same example, the weak-market price `1 * 3 / (3 - 1) = 3 / 2` is the unique maximizer
of the weak-market profit `(p - 1) * p ^ (-3)` over `p > 0`. -/
example (pbar : ℝ) (hpbar : 0 < pbar)
    (hfoc : ((fun p : ℝ => p ^ (-3 : ℝ)) pbar +
        (pbar - 1) * deriv (fun p : ℝ => p ^ (-3 : ℝ)) pbar) +
      ((fun p : ℝ => p ^ (-2 : ℝ)) pbar +
        (pbar - 1) * deriv (fun p : ℝ => p ^ (-2 : ℝ)) pbar) = 0) :
    ∀ p : ℝ, 0 < p → p ≠ 1 * 3 / (3 - 1) →
      (p - 1) * p ^ (-3 : ℝ) < (1 * 3 / (3 - 1) - 1) * (1 * 3 / (3 - 1) : ℝ) ^ (-3 : ℝ) :=
  (discrimination_raises_output_of_constant_elasticity
    (c := 1) (A_w := 1) (A_s := 1) (η_w := 3) (η_s := 2)
    (q_w := fun p => p ^ (-3 : ℝ)) (q_s := fun p => p ^ (-2 : ℝ))
    one_pos one_pos one_pos (by norm_num) (by norm_num) (fun p _ => by simp)
    (fun p _ => by simp) hpbar hfoc).1

end DomainsTest.Economics.Monopoly.ConstantElasticityDiscrimination
