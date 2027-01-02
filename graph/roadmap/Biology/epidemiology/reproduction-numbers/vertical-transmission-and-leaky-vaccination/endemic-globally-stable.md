# Theorem 3, global stability of the endemic equilibrium

For admissible parameters with
`ρ = 0`, `ε₁ = 0`, `0 < ε`, `0 < γ < 1` and `R₀ > 1`, let `x⋆` be an equilibrium in `Ω` with `E > 0`
(it exists and is unique by `existsUnique_endemic`). Then `x⋆` is stable for forward solutions in
`Ω`, and every forward solution that starts in `Ω` with `E + I + L > 0` tends to `x⋆`.

## Remarks

The source's Theorem 3 states only `ρ = ε₁ = 0` (Section 3) and leaves `ε > 0` and `0 < γ < 1` implicit: the proof of Theorem 2 assumes every parameter to be positive (Appendix B), and the proof of Theorem 3 uses `V/V*`, `I/I*`, `L/L*` and divides by `α γ` and `α (1 - γ)` (Appendix B, the change of variables before (A10) and the Lyapunov function after it). This is not part of the formal statement.

## Sources

- Y. Li, X. Liu and L. Wang, *Modelling the transmission dynamics and control of mumps in mainland China*, Int. J. Environ. Res. Public Health 15 (2018), 33, Section 3, Theorem 3 and Appendix B.
