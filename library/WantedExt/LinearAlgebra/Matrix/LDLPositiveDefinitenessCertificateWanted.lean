/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import MathlibExt.Analysis.Numerical.LDLChecker

/-!
# Exact LDL certificates for positive definiteness

A symmetric rational matrix is positive definite exactly when it factors as `L * diagonal d * Lᵀ`
with `L` unit lower-triangular and `d > 0`, and positive semidefinite when such a factorization
with `d ≥ 0` exists, possibly after a symmetric permutation. With exact certificates for a
quadratic Lyapunov function `P ≻ 0`, `AᵀP + PA ≺ 0`, the linear system `ẋ = Ax` is exponentially
stable. Main's `SOSCertificate.LDL.ldl_posSemidef` proves the semidefinite direction without a
permutation; `SOSCertificate.LDL.IsUnitLowerTriangular` is main's predicate.

## Main statement

* `exact_ldl_certificates`.

## References

* A. Schrijver, *Theory of Linear and Integer Programming*, John Wiley & Sons, 1986
  (not read; unverified).
-/

@[expose] public section

open Matrix

namespace SOSCertificate.LDL

/-- **Exact LDL certificates for positive definiteness.** For square rational matrices indexed
by `Fin n`, with `IsUnitLowerTriangular L` (zeros above the diagonal and ones on it):

1. a symmetric `M` is positive definite if and only if `M = L * diagonal d * Lᵀ` for a unit
   lower-triangular rational `L` and a rational vector `d` with all `d i > 0`;
2. a symmetric `M` is positive semidefinite if such a factorization with all `d i ≥ 0` exists,
   possibly only after a symmetric permutation, `M.submatrix σ σ = L * diagonal d * Lᵀ`;
3. if `P` has such a certificate with all `d i > 0` (so `P ≻ 0`) and `-(Aᵀ * P + P * A)` has one
   (so `AᵀP + PA ≺ 0`), then `ẋ = Ax` (with `A` read over `ℝ`) is exponentially stable: there
   are `C` and `α > 0` such that every solution `x : ℝ → (Fin n → ℝ)` of `x' = A x` satisfies
   `‖x t‖ ≤ C exp (-α t) ‖x 0‖` for all `t ≥ 0`, in the sup norm.

A proposed `(L, d)` is checked exactly by rational matrix multiplication (main's
`SOSCertificate.LDL.checkLDL`); that remark is computational and has no separate statement. -/
theorem_wanted exact_ldl_certificates (n : ℕ) :
    (∀ M : Matrix (Fin n) (Fin n) ℚ, M.IsSymm →
      (M.PosDef ↔ ∃ (L : Matrix (Fin n) (Fin n) ℚ) (d : Fin n → ℚ),
        IsUnitLowerTriangular L ∧ (∀ i, 0 < d i) ∧ M = L * diagonal d * Lᵀ)) ∧
    (∀ M : Matrix (Fin n) (Fin n) ℚ, M.IsSymm →
      (∃ (σ : Equiv.Perm (Fin n)) (L : Matrix (Fin n) (Fin n) ℚ) (d : Fin n → ℚ),
        IsUnitLowerTriangular L ∧ (∀ i, 0 ≤ d i) ∧
          M.submatrix σ σ = L * diagonal d * Lᵀ) → M.PosSemidef) ∧
    ∀ A P : Matrix (Fin n) (Fin n) ℚ,
      (∃ (L : Matrix (Fin n) (Fin n) ℚ) (d : Fin n → ℚ),
        IsUnitLowerTriangular L ∧ (∀ i, 0 < d i) ∧ P = L * diagonal d * Lᵀ) →
      (∃ (L : Matrix (Fin n) (Fin n) ℚ) (d : Fin n → ℚ),
        IsUnitLowerTriangular L ∧ (∀ i, 0 < d i) ∧ -(Aᵀ * P + P * A) = L * diagonal d * Lᵀ) →
      ∃ C α : ℝ, 0 < α ∧ ∀ x : ℝ → Fin n → ℝ,
        (∀ t, HasDerivAt x ((A.map ((↑) : ℚ → ℝ)) *ᵥ x t) t) →
          ∀ t, 0 ≤ t → ‖x t‖ ≤ C * Real.exp (-α * t) * ‖x 0‖

end SOSCertificate.LDL
