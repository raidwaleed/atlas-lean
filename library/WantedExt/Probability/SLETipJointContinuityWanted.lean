/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.Complex.Loewner.Defs

/-!
# Joint continuity of the inverse map at the SLE tip away from eight

For chordal `SLE_κ` in the upper half-plane with `κ ≠ 8`, the centred inverse Loewner map
`F(y, t) = f_t(W_t + i y)` extends almost surely to a continuous map on the closed quadrant
`[0, ∞) × [0, ∞)` with values in the closed upper half-plane. The statement reuses the chordal SLE
of `StatMech.SLE.IsChordalSLE`; the inverse map is described through the bijection
`g_t : D_t → ℍ` that the maximal Loewner evolution provides.
-/

@[expose] public section

namespace WantedExt.Probability.SLETipJointContinuity

open MeasureTheory Complex StatMech.SLE

/-- **Joint continuity of the inverse map at the SLE tip away from eight.** Let
`κ ∈ [0, ∞) \ {8}` and let `(D, g)` be chordal `SLE_κ` in the upper half-plane `ℍ`
(`IsChordalSLE κ B P D g`): the maximal Loewner evolution with coefficient `2` driven by
`W_t = √κ B_t` for a standard real Brownian motion `B` started at zero (`sleDriving κ B ω`), so
that `g_t` maps the unswallowed domain `D_t` bijectively onto `ℍ` for every `t ≥ 0`. Write `f_t`
for the inverse of `g_t` and `F(y, t) = f_t(W_t + i y)` for `y > 0`, `t ≥ 0`.

Then almost surely `F` extends continuously to the closed quadrant `[0, ∞) × [0, ∞)`, with values
in the closed upper half-plane. In the statement, the extension is a map `F` on `ℝ × ℝ`,
continuous on the quadrant with values in `{z | 0 ≤ Im z}` there, whose value at `(y, t)` with
`y > 0` is the point of `D_t` that `g_t` sends to `W_t + i y`, that is `f_t(W_t + i y)`. In
particular the extension gives the vertical boundary limits `lim_{y ↓ 0} f_t(W_t + i y)` at all
times on a single event of probability one.

Source: S. Rohde and O. Schramm, *Basic properties of SLE*, Annals of Mathematics 161 (2005),
883–924, §§2.1 and 3, Theorem 3.2, Corollary 3.5 and Theorem 3.6 (not read; unverified). -/
theorem_wanted exists_continuousOn_inverse_tip {Ω : Type*} [MeasurableSpace Ω] {κ : ℝ}
    (hκ : κ ≠ 8) {B : ℝ → Ω → ℝ} {P : Measure Ω} {D : Ω → ℝ → Set ℂ} {g : Ω → ℝ → ℂ → ℂ}
    (hSLE : IsChordalSLE κ B P D g) :
    ∀ᵐ ω ∂P, ∃ F : ℝ × ℝ → ℂ,
      ContinuousOn F (Set.Ici 0 ×ˢ Set.Ici 0) ∧
      (∀ p ∈ Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ), F p ∈ closedUpperHalfPlane) ∧
      ∀ y : ℝ, 0 < y → ∀ t : ℝ, 0 ≤ t →
        F (y, t) ∈ D ω t ∧ g ω t (F (y, t)) = (sleDriving κ B ω t : ℂ) + y * I

end WantedExt.Probability.SLETipJointContinuity
