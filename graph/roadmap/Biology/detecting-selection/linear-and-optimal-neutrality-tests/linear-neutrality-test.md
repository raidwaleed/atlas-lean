# General linear neutrality test

**General linear neutrality test** (Achaz 2009; Ramos-Onsins, Marmorini, Achaz and
Ferretti 2023, Eq. (3)). For a sample of `n` sequences with unfolded site frequency spectrum
`ξ i` (the number of segregating sites whose derived allele is carried by exactly `i` of the
sequences, `1 ≤ i ≤ n - 1`), real weights `W i` (the `Ω_i` of the sources) and the law `μ` of
the spectrum under the neutral model,
`T_W = ∑_{i=1}^{n-1} i W_i ξ_i / √Var_μ(∑_{j=1}^{n-1} j W_j ξ_j)`.
The numerator is the weighted sum `thetaWeighted n W ξ`. The variance in the denominator is a
number computed under `μ`, so `T_W` is a statistic of the spectrum, which can also be evaluated
under other laws of `ξ`. It is a neutrality test when `∑_{i=1}^{n-1} W_i = 0`: then under the
neutral means `E_μ ξ_i = θ L / i` it has mean `0` (`integral_linearNeutralityTest`), and it has
variance `1` under `μ` when the variance of the numerator is not `0`
(`variance_linearNeutralityTest`). With Lean's `x / 0 = 0`, `T_W = 0` when that variance is `0`,
as `Var` is by convention for an almost everywhere strongly measurable numerator that is not
square integrable.
