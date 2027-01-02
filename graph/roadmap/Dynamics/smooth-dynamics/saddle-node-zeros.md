# Fold of the zeros of a one-parameter family

Let `F₀ : ℝ → ℝ` be differentiable and
`B : ℝ → ℝ` be `C¹`, with `F₀ c = 0`, `F₀'(c) = 0` and `F₀''(c) ≠ 0`, and let `δ₀ > 0`. There are
`δ ∈ (0, δ₀]` and `η > 0` such that `c` is the only zero of `F₀` in `(c - δ, c + δ)` and, for
every `μ` with `0 < |μ| < η`, the zeros of `F₀ - μ B` in `(c - δ, c + δ)` are: exactly two,
`a ∈ (c - δ, c)` and `b ∈ (c, c + δ)`, at which the derivatives of `F₀ - μ B` have opposite signs,
if `μ F₀''(c) B(c) > 0`; none if `μ F₀''(c) B(c) < 0`. No transversality condition `B c ≠ 0` is
assumed: when `B c = 0` neither sign case occurs. The transversal case `B c ≠ 0` for `C²`
functions `F₀` and `B` is a special case.

Kuznetsov's version: for `ẋ = f(x, α)` with `f` smooth, `f(0, 0) = 0`, `f_x(0, 0) = 0`,
`a(0) = f_xx(0, 0) / 2 ≠ 0` and `f_α(0, 0) ≠ 0`, the system is locally topologically equivalent
near the origin to `ẏ = β + σ y²` with `σ = sign a(0) = ±1`, which has two equilibria, one stable
and one unstable, for `σ β < 0` and none for `σ β > 0`. For
`f(x, α) = F₀(c + x) - α B(c + x)`, the transversality condition `f_α(0, 0) ≠ 0` is `B c ≠ 0`,
the case in which the fold is nondegenerate.

## Sources

- Yu. A. Kuznetsov, *Saddle-node bifurcation*, Scholarpedia 1(10):1859 (2006), section "One-dimensional Case". The form here, for differentiable `F₀` and `C¹` `B` on an explicit interval and without the transversality condition, and its proof are derived here.
