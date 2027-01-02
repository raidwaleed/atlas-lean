# Endpoint dichotomy and translation of heat lifetime

Let $L,\kappa>0$, $c=\kappa\pi^2/L^2$ and $f\in L^2(0,L;\mathbb R)$ for
Lebesgue measure. Use the [Dirichlet heat semigroup and lifetime](backward-heat-range-and-the-exact-coefficient-lifetime.md):
$S_t$ multiplies the normalized sine coefficients $f_n$, $n\ge1$, by
$e^{-cn^2t}$ for $t\ge0$. The lifetime $T_f$ is the supremum of the finite
$s\ge0$ for which $S_sg_s=f$ has a solution in this space. Write $g_s$
for that unique earlier profile only at such times.

Suppose $0\lt T_f\lt\infty$. As $s$ increases to $T_f$ from below, there
are two alternatives:

- If $\sum_{n\ge1}e^{2cn^2T_f}|f_n|^2$ is finite, the endpoint profile
  $g_{T_f}$ exists and $\|g_s-g_{T_f}\|_2\to0$.
- Otherwise there is no endpoint profile and $\|g_s\|_2\to+\infty$.

For every $f$ and every finite $t\ge0$,

$$
T_{S_tf}=T_f+t,
$$

where $+\infty+t=+\infty$. For finite $T_f$, the endpoint $T_f+t$ is
admissible for $S_tf$ if and only if $T_f$ is admissible for $f$. This
includes $T_f=0$, where the earlier profile at zero is $f$ itself and no
limit from below is asserted. Infinite lifetime describes only finite
admissible times.

For each finite $T>0$, the profiles with respective coefficients

$$
f_n=\frac{e^{-cn^2T}}{n}\qquad\text{and}\qquad f_n=e^{-cn^2T}
$$

both have lifetime $T$. The first admits a profile at $T$ and the second
does not.

## Depends on

- [Backward heat range and the exact coefficient lifetime](backward-heat-range-and-the-exact-coefficient-lifetime.md), including the normalized sine coefficients, admissibility and earlier profiles.
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)

## Proof depends on

- [Expansion in a Hilbert basis](../../../hilbert-spaces/orthogonal-systems-and-general-orthogonal-series/hilbert-basis-expansion.md) and [Parseval's identity](../../../hilbert-spaces/orthogonal-systems-and-general-orthogonal-series/parseval-for-a-hilbert-basis.md).
- [Dominated convergence](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md) for counting measure and continuity of finite sums of exponentials.
- [Convergence of a geometric series](../../../sequences-and-series/convergence/limits-of-specific-sequences-and-partial-sums/geometric-series-convergence.md) and [the shifted $p$-series](../../../sequences-and-series/convergence/shifted-p-series.md) with shift one and exponent two.
- [The logarithm grows more slowly than every positive power](../../../asymptotic-analysis/growth-rates-and-asymptotic-scales/logarithm-is-little-o-of-every-positive-power.md)

## Expansion

Distinguish a norm limit from divergence of the norms. Compare endpoint
feasibility before and after a finite forward step, and check both families
of coefficients at their common threshold.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=220), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026), §6.1.1, (6.1.5)–(6.1.9), printed pp. 209–210 (not read; unverified), for the interval heat equation and sine coefficients. The endpoint alternatives, shift law and examples are derived here.
