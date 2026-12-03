/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Smith–Fretwell optimal offspring size

A parent with reproductive budget `R > 0` produces `N = R / s` offspring of investment size `s > 0`,
each achieving fitness `f(s)`, giving parental fitness `W(s) = (R / s) * f(s)`. Smith and Fretwell
(1974) showed that optimal offspring size maximizes fitness per unit investment `f(s) / s`—hence
is independent of the reproductive budget `R`—and satisfies the tangency condition
`f'(s*) = f(s*) / s*` at any interior optimum where `f` is differentiable.

## Main definitions

* `parentalFitness R f s`: the parental fitness `(R / s) * f s`.

## Main results

* `isMaxOn_iff_div`: for `R > 0` and `ss > 0`, `ss` maximizes `parentalFitness R f` on `(0, ∞)`
  iff `ss` maximizes `s ↦ f s / s` on `(0, ∞)`.
* `deriv_eq_div_of_isMaxOn`: if `R > 0`, `ss > 0` maximizes `parentalFitness R f` on `(0, ∞)`, and
  `f` is differentiable at `ss`, then `deriv f ss = f ss / ss`.

## References

* C. C. Smith and S. D. Fretwell, *The optimal balance between size and number of offspring*,
  Am. Nat. **108** (1974), 499–506. https://doi.org/10.1086/282929
-/

@[expose] public section

namespace Domains.Biology.Ecology.SmithFretwell

open Filter Set Topology

/-- **Parental fitness.** For reproductive budget `R`, offspring fitness curve `f : ℝ → ℝ`, and
offspring size `s`, the parental fitness is `R / s * f s`. -/
noncomputable def parentalFitness (R : ℝ) (f : ℝ → ℝ) (s : ℝ) : ℝ := R / s * f s

/-- **The optimal size does not depend on the budget** (Smith & Fretwell 1974): for every
reproductive budget `R > 0`, function `f : ℝ → ℝ`, and candidate size `ss > 0`, `ss` maximizes
`parentalFitness R f s` over all `s > 0` if and only if `ss` maximizes `f s / s` over all `s > 0`.

Source: Smith and Fretwell (1974). -/
theorem isMaxOn_iff_div (R : ℝ) (hR : 0 < R) (f : ℝ → ℝ) (ss : ℝ) (hss : 0 < ss) :
    (∀ s : ℝ, 0 < s → parentalFitness R f s ≤ parentalFitness R f ss) ↔
      ∀ s : ℝ, 0 < s → f s / s ≤ f ss / ss := by
  have _ := hss
  have hrewrite (s : ℝ) : parentalFitness R f s = R * (f s / s) := by
    simp only [parentalFitness]
    ring
  simp_rw [hrewrite, mul_le_mul_iff_right₀ hR]

/-- **The Smith–Fretwell tangency condition** (Smith & Fretwell 1974): for every reproductive budget
`R > 0`, function `f : ℝ → ℝ`, and interior optimum `ss > 0`, if `parentalFitness R f s ≤
parentalFitness R f ss` for all `s > 0` and `DifferentiableAt ℝ f ss`, then
`deriv f ss = f ss / ss`.

Source: Smith and Fretwell (1974). -/
theorem deriv_eq_div_of_isMaxOn (R : ℝ) (hR : 0 < R) (f : ℝ → ℝ) (ss : ℝ)
    (hss : 0 < ss) (hmax : ∀ s : ℝ, 0 < s → parentalFitness R f s ≤ parentalFitness R f ss)
    (hf : DifferentiableAt ℝ f ss) :
    deriv f ss = f ss / ss := by
  have hmax' : ∀ s : ℝ, 0 < s → f s / s ≤ f ss / ss :=
    (isMaxOn_iff_div R hR f ss hss).mp hmax
  have hloc : IsLocalMax (fun s => f s / s) ss :=
    Filter.eventually_of_mem (Ioi_mem_nhds hss) fun s hs => hmax' s hs
  have hd : HasDerivAt (fun s => f s / s) ((deriv f ss * ss - f ss * 1) / ss ^ 2) ss :=
    hf.hasDerivAt.div (hasDerivAt_id' ss) hss.ne'
  have hzero : (deriv f ss * ss - f ss * 1) / ss ^ 2 = 0 := hloc.hasDerivAt_eq_zero hd
  have hnum : deriv f ss * ss - f ss * 1 = 0 :=
    (div_eq_zero_iff.mp hzero).resolve_right (pow_ne_zero 2 hss.ne')
  exact (eq_div_iff hss.ne').mpr (by linarith)

end Domains.Biology.Ecology.SmithFretwell
