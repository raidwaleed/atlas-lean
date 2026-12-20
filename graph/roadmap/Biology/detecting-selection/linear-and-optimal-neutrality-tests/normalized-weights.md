# Normalized weight-consistent weights

**Normalized weight-consistent weights** (Ramos-Onsins et al. 2023, Eq. (10)): from the
weight functions `w`, `w'` of two estimators, the weights
`W_i^{(n)} = w(i / n) / ∑_{j=1}^{n-1} w(j / n) - w'(i / n) / ∑_{j=1}^{n-1} w'(j / n)`: the
difference of the weights of two estimators, each divided by its normalizing sum, so that it
sums to `1` when that sum is nonzero. When both normalizing sums `∑_{j=1}^{n-1} w(j / n)` and
`∑_{j=1}^{n-1} w'(j / n)` are nonzero, the weights sum to `0` (`sum_normalizedWeights`). Unit
integrals do not ensure that at a given `n`: for `n = 2`, `w(f) = 12 (f - 1/2)²` has
`∫₀¹ w = 1` but vanishes at the only sample frequency `1/2`. With Lean's `x / 0 = 0`, a term
whose normalizing sum is `0` is `0`. When `w` and `w'` have bounded variation on `[0, 1]` and
`∫₀¹ w = ∫₀¹ w' = 1`, `n W_i^{(n)}` is within `O(1 / n)` of `w(i / n) - w'(i / n)`, so that
`n W_i^{(n)} ≃ w(i / n) - w'(i / n)` (`exists_abs_mul_normalizedWeights_sub_le`).
