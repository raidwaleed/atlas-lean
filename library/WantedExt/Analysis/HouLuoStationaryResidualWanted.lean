/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

public section

namespace WantedExt.Analysis.HouLuoStationaryResidualWanted

open Filter MeasureTheory
open scoped Topology

/-- **Stationary residual of a rescaled Hou–Luo profile.** Let $\bar\theta\in C^2(\mathbb R)$
and $\bar\omega\in C^1(\mathbb R)$ be real-valued, with $\bar\theta'$ and $\bar\omega$ odd.
Suppose the Hilbert transform $H\bar\omega$ is continuous, where $H\bar\omega(x)$ is the
joint limit of $\pi^{-1}\int_{\{|y|\le R,\ |y-x|\ge\varepsilon\}}
\bar\omega(y)/(x-y)\,dy$ as $\varepsilon\downarrow 0$ and $R\to\infty$.
Let $\bar u' = H\bar\omega$ and $\bar u(0)=0$. For real coefficients
$\bar c_l,\bar c_\omega$, the stationary residual is the ordered pair
$(F_\theta,F_\omega)$ defined at every $x\in\mathbb R$ by
$$
\begin{aligned}
F_\theta(x) &=
  (2\bar c_\omega-\bar u'(x))\bar\theta'(x)
  -(\bar c_l x+\bar u(x))\bar\theta''(x),\\
F_\omega(x) &=
  \bar\theta'(x)+\bar c_\omega\bar\omega(x)
  -(\bar c_l x+\bar u(x))\bar\omega'(x).
\end{aligned}
$$
These hypotheses specify the admissible profiles but are not needed to construct the pair:
the derivative operator takes no differentiability proof.

Source: J. Chen, T. Y. Hou, and D. Huang, “Asymptotically self-similar blowup of the
Hou–Luo model for the 3D Euler equations”, Ann. PDE 8 (2022), Article 24,
doi:10.1007/s40818-022-00140-7; locations in arXiv:2106.05422v2, §3.1, equation (3.2). -/
def_wanted stationaryResidual
    (θ ω : ℝ → ℝ) (cL cω : ℝ)
    (_hθ : ContDiff ℝ 2 θ) (_hω : ContDiff ℝ 1 ω)
    (_hθodd : ∀ x : ℝ, deriv θ (-x) = -(deriv θ x))
    (_hωodd : ∀ x : ℝ, ω (-x) = -(ω x))
    (Hω : ℝ → ℝ)
    (_hPV : ∀ x : ℝ,
      Tendsto
        (fun p : ℝ × ℝ =>
          Real.pi⁻¹ *
            (∫ y in {z : ℝ | abs z ≤ p.2 ∧ p.1 ≤ abs (z - x)}, ω y / (x - y)))
        (nhdsWithin (0 : ℝ) (Set.Ioi 0) ×ˢ (atTop : Filter ℝ))
        (𝓝 (Hω x)))
    (_hHω : Continuous Hω)
    (u : ℝ → ℝ) (_hu : ∀ x : ℝ, HasDerivAt u (Hω x) x) (_hu0 : u 0 = 0) :
    {F : (ℝ → ℝ) × (ℝ → ℝ) //
      ∀ x : ℝ,
        F.1 x = (2 * cω - deriv u x) * deriv θ x -
          (cL * x + u x) * deriv (deriv θ) x ∧
        F.2 x = deriv θ x + cω * ω x - (cL * x + u x) * deriv ω x}

end WantedExt.Analysis.HouLuoStationaryResidualWanted
