/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Lyapunov.Positive

/-! # Tests for the positive Lyapunov equation -/

open MathlibExt
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

-- With R = 1, even a candidate not assumed self-adjoint must be X.
example (X Y : Module.End ℂ E) (hX : X.IsSymmetric) (hY : Y + Y = 2 * X) : Y = X := by
  have hp (v : E) (hv : v ≠ 0) : 0 < (⟪v, (1 : Module.End ℂ E) v⟫_ℂ).re := by
    rw [one_apply_eq_self, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
      ← Complex.ofReal_pow, Complex.ofReal_re]
    exact pow_pos (norm_pos_iff.mpr hv) _
  have h := lyapunov_positive_unique 1 X LinearMap.IsSymmetric.one hp hX
  exact h.1.unique (by simpa only [one_mul, mul_one] using hY) (by rw [one_mul, mul_one, two_mul])

-- In dimension zero the positivity condition is vacuous.
example [Subsingleton E] : ∃! Y : Module.End ℂ E, 0 * Y + Y * 0 = 2 * 0 :=
  (lyapunov_positive_unique (0 : Module.End ℂ E) 0 LinearMap.IsSymmetric.zero
    (fun v hv ↦ (hv (Subsingleton.elim v 0)).elim) LinearMap.IsSymmetric.zero).1
