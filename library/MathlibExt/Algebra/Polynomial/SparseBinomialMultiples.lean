/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.Polynomial.Pochhammer

/-!
# Pascal minors for sparse polynomial multiples
-/

namespace MathlibExt

/-- For any `k` natural row indices `j`, multiply the determinant of the first `k` Pascal
columns on those rows by the product of the column factorials. The result is the product
of the signed differences `j b - j a` over `a < b`, in the given row order. Rows may repeat
and `k` may be zero. The entry in column `r` is zero when `r > j a`.

This uses `Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde` for the monic falling
factorials and `Matrix.det_vandermonde` for the signed product. -/
public theorem factorial_mul_det_binomial_eq_vandermonde (k : ℕ) (j : Fin k → ℕ) :
    (∏ r : Fin k, (Nat.factorial r.val : ℤ)) *
      (Matrix.of fun a r : Fin k => (Nat.choose (j a) r.val : ℤ)).det =
      ∏ a : Fin k, ∏ b ∈ Finset.Ioi a, ((j b : ℤ) - j a) := by
  rw [← Matrix.det_mul_row]
  simpa only [Matrix.det_vandermonde, descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, Matrix.of_apply] using
    (Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde (fun a => (j a : ℤ))
      (fun r => descPochhammer ℤ r.val) (fun _ => descPochhammer_natDegree ℤ _)
      (fun _ => monic_descPochhammer ℤ _)).symm

/-- For `k ≥ 1` strictly increasing natural row indices, the integer determinant of the first
`k` Pascal columns times the product of their factorials is the Vandermonde product. For
`k = 1` both sides are one. Positivity and strict increase specify the minor but are not
needed by `factorial_mul_det_binomial_eq_vandermonde`, which keeps the given row order. -/
public theorem factorial_mul_det_binomial_eq_vandermonde_of_strictMono {k : ℕ} (_hk : 1 ≤ k)
    (j : Fin k → ℕ) (_hj : StrictMono j) :
    (∏ r : Fin k, (Nat.factorial r.val : ℤ)) *
      (Matrix.of fun a r : Fin k => (Nat.choose (j a) r.val : ℤ)).det =
      ∏ a : Fin k, ∏ b ∈ Finset.Ioi a, ((j b : ℤ) - j a) :=
  factorial_mul_det_binomial_eq_vandermonde k j

end MathlibExt
