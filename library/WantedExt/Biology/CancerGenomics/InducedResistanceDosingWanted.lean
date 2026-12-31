/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.CancerGenomics.InducedResistanceDosing
public import Domains.Biology.CancerGenomics.InducedResistanceDosingExistsIsExtremalLiftOfIsTimeOptimal
public import Domains.Biology.CancerGenomics.InducedResistanceDosingBangBangBeforeCriticalLine

/-!
# Time-optimal dosing with drug-induced resistance: maximum principle and synthesis

Greene, Sanchez-Tapia and Sontag's maximum-principle analysis of the time-optimal dosing problem
of `Domains.Biology.CancerGenomics.InducedResistanceDosing`, for parameters `P` (rates `ε ≥ 0`,
`α ≥ 0`, `d > 0`, `0 ≤ p_r < 1`, maximal dose `M > 0`, critical volume `0 < V_c < 1 - ε`) and an
initial state `x₀` in the pre-failure region `Ω_c` with `x₀₁ > 0`. Before the trajectory first
reaches the critical line `x₁ + x₂ = V_c`, an optimal trajectory carries an extremal lift of the
unconstrained maximum principle; for `α > 0`, under the source's standing assumption
`c / a ≤ V_c` and `c / b ≤ V_c`, the optimal dose takes only the values `0` and `M` there; and,
for `α = 0` and `ε > 0`, every optimal dose has the switching structure `(YX)ⁿ u_p Y` on
`[0, t_c]`.

The proved parts of the analysis (the boundary control, the location of singular arcs on the line
`a x₁ + b x₂ = c` and their absence for `α = 0`) are in the model module.

## The restriction to `α = 0`

Derived here: for `α > 0` an optimal dose need not have the switching structure `(YX)ⁿ u_p Y`,
even when `c / a ≤ V_c` and `c / b ≤ V_c`. Take `ε = 0`, `α = 1/50`, `d = 1`, `p_r = 1/250`,
`M = 13/20`, `V_c = 22/25` and `x₀ = (22/25, 0)`, so that `c / a < 0.504` and `c / b < 0.833`.
The failure time is the largest `T` such that `x₁ + x₂ ≤ V_c` throughout `[0, T]`.

* An optimal dose from `x₀` exists, and every optimal dose from `x₀` holds the tumour at `V_c` for
  a positive time at the start. So an optimal dose with the structure would be of the form
  `u_p Y`; the failure time of a dose of this form is less than `856`.
* The dose that holds the tumour at `V_c` until `x₁ = 0.635052`, equals `M` for the next `252.4`
  units of time, equals `0` until the tumour is back at `V_c`, holds it there until
  `x₁ = 0.0051`, and equals `M` from then on, has its failure time in
  `[862.19333537, 862.19333538]`.

These values were checked by two independent computations, one of them with interval arithmetic.
From this `x₀`, doses with the structure have failure times arbitrarily close to the optimal one,
and none attains it. Whether for `α > 0` every optimal dose has the form `(Y X u_p)ⁿ Y` for some
`n` is not settled here.

## References

* J. M. Greene, C. Sanchez-Tapia and E. D. Sontag, "Mathematical details on a cancer resistance
  model", *Frontiers in Bioengineering and Biotechnology* 8 (2020), 501, Sections 4–5,
  <https://doi.org/10.3389/fbioe.2020.00501>.
-/

open MeasureTheory Set Domains.Biology.CancerGenomics.InducedResistanceDosing

@[expose] public section

namespace WantedExt.Biology.CancerGenomics.InducedResistanceDosingWanted

/-- **Synthesis of the time-optimal dose without induced resistance** (Greene, Sanchez-Tapia and
Sontag 2020, Theorem 17, the case `α = 0` and `ε > 0`). Let `α = 0` and `ε > 0`. Let `u` with
trajectory `x` be time-optimal from `x₀` with failure time `T`, where `x₀ ∈ Ω_c` and `x₀₁ > 0`.
Then `u` has the switching structure `(YX)ⁿ u_p Y` on `[0, T]`: maximal-dose (`Y`) and
treatment-free (`X`) arcs alternate, then the boundary control `u_p` holds the tumour at `V_c`,
then a final maximal-dose arc, any of these arcs possibly absent.
Source: J. M. Greene, C. Sanchez-Tapia and E. D. Sontag, *Mathematical details on a cancer
resistance model*, Frontiers in Bioengineering and Biotechnology 8 (2020), 501,
<https://doi.org/10.3389/fbioe.2020.00501>, Section 5, Theorem 17 and Eq. (74). -/
public theorem_wanted hasSwitchingStructure_of_isTimeOptimal (P : Params) (hα : P.α = 0)
    (hε : 0 < P.ε) {x₀ : ℝ × ℝ} {u : ℝ → ℝ} {x : ℝ → ℝ × ℝ} {T : ℝ}
    (hopt : IsTimeOptimal P x₀ u x T) (hx₀ : x₀ ∈ preFailureRegion P) (hx₀₁ : 0 < x₀.1) :
    HasSwitchingStructure P u x T

end WantedExt.Biology.CancerGenomics.InducedResistanceDosingWanted
