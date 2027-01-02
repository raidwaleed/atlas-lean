/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.SpecialFunctions.Bessel
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# The radial Hankel transform

The radial Hankel transform of order `ν` is normalized so that, for `ν = n / 2 - 1`, it is the
radial kernel of a function of the Laplacian on `ℝⁿ`.

## Main definitions

* `MetaMathlibExt.RadialHankel.transform`: the radial Hankel transform of a real order.

## References

* [G. Teschl, *Mathematical Methods in Quantum Mechanics* (§7.5)][teschl2014mathematical]
-/

@[expose] public section

open MeasureTheory Set Real

namespace MetaMathlibExt.RadialHankel

/-- The radial Hankel transform of a real order `ν`, for a function `f : ℝ → ℂ` and `r : ℝ`:
$$T_\nu f(r) = (2\pi)^{-(\nu+1)} \int_0^\infty f(s)\,(s/r)^\nu J_\nu(rs)\,s\,ds.$$
Here `J_ν` is the Bessel function of the first kind `MetaMathlibExt.besselJ`, the integral is a
Bochner integral over `(0, ∞)` for Lebesgue measure, and `(s/r)^ν` is the real power.

The definition asks for no condition on `f` or `r`. It is meant for `r > 0`, where every factor is
the classical one. Elsewhere, and for non-integrable integrands, Lean's conventions apply (`0` for
a non-integrable integral).

Source: [G. Teschl, *Mathematical Methods in Quantum Mechanics* (§7.5, with the normalization of
Theorem 7.22, (7.61)–(7.62), p. 203)][teschl2014mathematical]. -/
noncomputable def transform (ν : ℝ) (f : ℝ → ℂ) (r : ℝ) : ℂ :=
  (((2 * π) ^ (-(ν + 1)) : ℝ) : ℂ) *
    ∫ s in Ioi (0 : ℝ), f s * (((s / r) ^ ν : ℝ) : ℂ) * besselJ ν ((r * s : ℝ) : ℂ) * (s : ℂ)

end MetaMathlibExt.RadialHankel
