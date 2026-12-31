# Synthesis of the time-optimal dose without induced resistance

**Synthesis of the time-optimal dose without induced resistance** (Greene, Sanchez-Tapia and
Sontag 2020, Theorem 17, the case `α = 0` and `ε > 0`). Let `α = 0` and `ε > 0`. Let `u` with
trajectory `x` be time-optimal from `x₀` with failure time `T`, where `x₀ ∈ Ω_c` and `x₀₁ > 0`.
Then `u` has the switching structure `(YX)ⁿ u_p Y` on `[0, T]`: maximal-dose (`Y`) and
treatment-free (`X`) arcs alternate, then the boundary control `u_p` holds the tumour at `V_c`,
then a final maximal-dose arc, any of these arcs possibly absent.

## Remarks

Derived here: for `α > 0` a time-optimal dose need not have the structure `(YX)ⁿ u_p Y`, even
when `c / a ≤ V_c` and `c / b ≤ V_c`, where [`a`](line-a.md), [`b`](line-b.md) and
[`c`](line-c.md) are the coefficients of the
[line of singular arcs](line-of-switching-function-eq-zero.md) `a x₁ + b x₂ = c`. Take the
[parameters](params-6.md) `ε = 0`, `α = 1/50`, `d = 1`, `p_r = 1/250`, `M = 13/20` and
`V_c = 22/25`, and `x₀ = (22/25, 0)`, so that `c / a < 0.504` and `c / b < 0.833`. The failure
time of a dose is the largest `T` such that `x₁ + x₂ ≤ V_c` throughout `[0, T]`.

- A time-optimal dose from `x₀` exists, and every time-optimal dose from `x₀` holds the tumour at
  `V_c` for a positive time at the start. So a time-optimal dose with the structure would be of
  the form `u_p Y`; the failure time of a dose of this form is less than `856`.
- The dose that holds the tumour at `V_c` until `x₁ = 0.635052`, equals `M` for the next `252.4`
  units of time, equals `0` until the tumour is back at `V_c`, holds it there until
  `x₁ = 0.0051`, and equals `M` from then on, has its failure time in
  `[862.19333537, 862.19333538]`.

These values were checked by two independent computations, one of them with interval arithmetic.
From this `x₀`, doses with the structure have failure times arbitrarily close to the optimal one,
and none attains it. Whether for `α > 0` every time-optimal dose has the form `(Y X u_p)ⁿ Y` for
some `n` is not settled here.

## Sources

- J. M. Greene, C. Sanchez-Tapia and E. D. Sontag, *Mathematical details on a cancer resistance model*, Frontiers in Bioengineering and Biotechnology 8 (2020), 501, <https://doi.org/10.3389/fbioe.2020.00501>, Section 5, Theorem 17 and Eq. (74).
