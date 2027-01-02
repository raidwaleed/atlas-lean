/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.MeasureTheory.Integral.InteriorPrincipalValue
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # Glauert's principal-value integrals of Chebyshev polynomials -/

open MeasureTheory Polynomial Polynomial.Chebyshev Real

namespace WantedExt.Physics

/-- **Principal-value integrals of Chebyshev polynomials (Glauert's integrals).**
Let `T n` and `U n` be Mathlib's Chebyshev polynomials of the first and second kinds over `ℝ`,
indexed by integers, so that `U (-1) = 0`. For every natural number `n` and every `x` with
`-1 < x < 1`:

1. For every `ε` with `0 < ε < min (1 + x) (1 - x)`, the function
   `y ↦ T n (y) / ((y - x) * √(1 - y ^ 2))` is integrable on `[-1, x - ε]` and on `[x + ε, 1]`,
   and its principal value on `[-1, 1]` at `x` is `π * U (n - 1) (x)`: the sum of its
   integrals over these two intervals tends to that value as `ε → 0⁺`.
2. If `1 ≤ n`, then for every such `ε` the function
   `y ↦ U (n - 1) (y) * √(1 - y ^ 2) / (y - x)` is integrable on both intervals, and its
   principal value on `[-1, 1]` at `x` is `-(π * T n (x))`.

The principal value is `intervalIntegral.HasInteriorPrincipalValue`, with cutoffs symmetric
about `x`. In particular the first principal value is `0` for `n = 0` and `π` for `n = 1`,
since `U (-1) = 0` and `U 0 = 1`.

Lean's conventions do not change these integrals. On the truncated intervals a denominator
vanishes only at `y = -1` and `y = 1`, in the first integrand, which Lean sets to `0` there, a
set of measure zero; and on them `-1 ≤ y ≤ 1`, so `1 - y ^ 2 ≥ 0` and `√(1 - y ^ 2)` is the
usual square root. Mathlib's polynomials satisfy `T n (cos θ) = cos (n θ)` and
`U n (cos θ) * sin θ = sin ((n + 1) θ)` for every integer `n` and real `θ`.

Sources: F. W. J. Olver et al. (eds.), *NIST Digital Library of Mathematical Functions*,
Release 1.2.9 of 2026-12-15 (not read; unverified), eqs. (18.17.42) and (18.17.43),
§18.17(viii), the principal value of §1.4(v), eq. (1.4.24), and the convention of §18.2(iii)
that the polynomial of index `-1` is `0`; H. J. Allen, *General theory of airfoil sections
having arbitrary shape or pressure distribution*, NACA Report 833 (1945) (not read;
unverified), eq. (7), p. 2. -/
public theorem_wanted glauert_principal_value_integrals (n : ℕ) {x : ℝ} (hx₁ : -1 < x)
    (hx₂ : x < 1) :
    ((∀ ε : ℝ, 0 < ε → ε < min (1 + x) (1 - x) →
        IntervalIntegrable (fun y => (T ℝ n).eval y / ((y - x) * √(1 - y ^ 2))) volume
          (-1) (x - ε) ∧
        IntervalIntegrable (fun y => (T ℝ n).eval y / ((y - x) * √(1 - y ^ 2))) volume
          (x + ε) 1) ∧
      intervalIntegral.HasInteriorPrincipalValue
        (fun y => (T ℝ n).eval y / ((y - x) * √(1 - y ^ 2))) (-1) x 1
        (π * (U ℝ ((n : ℤ) - 1)).eval x)) ∧
    (1 ≤ n →
      (∀ ε : ℝ, 0 < ε → ε < min (1 + x) (1 - x) →
        IntervalIntegrable (fun y => (U ℝ ((n : ℤ) - 1)).eval y * √(1 - y ^ 2) / (y - x))
          volume (-1) (x - ε) ∧
        IntervalIntegrable (fun y => (U ℝ ((n : ℤ) - 1)).eval y * √(1 - y ^ 2) / (y - x))
          volume (x + ε) 1) ∧
      intervalIntegral.HasInteriorPrincipalValue
        (fun y => (U ℝ ((n : ℤ) - 1)).eval y * √(1 - y ^ 2) / (y - x)) (-1) x 1
        (-(π * (T ℝ n).eval x)))

end WantedExt.Physics
