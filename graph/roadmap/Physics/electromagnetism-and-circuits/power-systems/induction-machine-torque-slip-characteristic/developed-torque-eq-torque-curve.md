# For R₂, ω_s > 0, R_th ≥ 0, and s > 0, the developed torque is the torque curve

Let `R₂ > 0`, `ω_s > 0`, `R_th ≥ 0`, `X_eq` real, `V_th` complex and `s > 0` (no upper bound
`s ≤ 1` is required; dropping `s ≤ 1` is derived here). The [developed torque](developed-torque.md)
of the [rotor current](rotor-current.md) `I₂ = V_th s / (R_th s + R₂ + i X_eq s)` equals
`T(s) = 3 ‖V_th‖² R₂ s / (ω_s ((R_th s + R₂)² + (X_eq s)²))`.

The right-hand side is the [torque curve](torque-curve.md) `T(s)`; read the other way, for `s > 0`
the torque curve equals the developed torque of the model current.
