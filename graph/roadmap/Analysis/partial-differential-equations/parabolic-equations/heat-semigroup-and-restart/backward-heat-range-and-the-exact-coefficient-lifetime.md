# Backward heat range and the exact coefficient lifetime

Let $L,\kappa>0$ and $c=\kappa\pi^2/L^2$. Work in the real Hilbert space
$H=L^2(0,L;\mathbb R)$ for Lebesgue measure. For $n\ge1$ and $g\in H$ put

$$
e_n(x)=\sqrt{2/L}\sin(n\pi x/L),\qquad g_n=\int_0^L g(x)e_n(x)\,dx.
$$

The forward heat semigroup for $u_t=\kappa u_{xx}$ with homogeneous
Dirichlet ends is the strongly continuous contraction semigroup given by

$$
S_tg=\sum_{n\ge1}e^{-cn^2t}g_ne_n,\qquad t\ge0,
$$

with convergence in $H$. For a present profile $f\in H$, a finite time
$s\ge0$ is **admissible** if $S_sg=f$ for some earlier profile $g\in H$.
Define the lifetime $T_f$ as the supremum of the admissible times and put

$$
W_f(s)=\sum_{n\ge1} e^{2cn^2s}|f_n|^2.
$$

A time $s$ is admissible exactly when $W_f(s)$ is finite. In that case
the earlier profile $g_s$ is unique, with coefficients
$(g_s)_n=e^{cn^2s}f_n$ and squared norm $\|g_s\|_2^2=W_f(s)$.

The lifetime satisfies

$$
T_f=\liminf_{n\to\infty}\frac{-\log |f_n|}{cn^2}\in[0,+\infty].
$$

A zero coefficient contributes $+\infty$ to the sequence of rates. The
limit inferior is the supremum of the tail infima in the extended reals.
Every $0\le s\lt T_f$ is admissible and no $s>T_f$ is. A finite endpoint
$T_f$ is admissible exactly when $W_f(T_f)$ is finite. Time zero is always
admissible. Infinite lifetime means admissibility at every finite
nonnegative time, with no profile asserted at infinity. This includes
all finitely supported coefficient sequences, even the zero sequence.

## Depends on

- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [The sine Hilbert basis of $L^2([0,1])$](../../../ordinary-differential-equations/boundary-value-problems-and-sturm-theory/green-s-operator-of-the-dirichlet-laplacian-on-0/sine-hilbert-basis.md), rescaled to $(0,L)$.
- [Strongly continuous contraction semigroups](../../../operator-theory/strongly-continuous-contraction-semigroups.md)
- [Least upper bound of a subset](../../../../Order/ordered-sets/preorders-partial-orders-and-bounds/supremum.md)

## Proof depends on

- [Single-mode solution of the Dirichlet heat equation](../heat-equation/single-mode-solution-of-the-dirichlet-heat-equation.md) and change of variables under interval dilation.
- [Hilbert basis coordinates](../../../hilbert-spaces/orthogonal-systems-and-general-orthogonal-series/coordinates-in-a-hilbert-basis.md), [expansion](../../../hilbert-spaces/orthogonal-systems-and-general-orthogonal-series/hilbert-basis-expansion.md) and [Parseval's identity](../../../hilbert-spaces/orthogonal-systems-and-general-orthogonal-series/parseval-for-a-hilbert-basis.md).
- [Series formula for a diagonal operator](../../../operator-theory/integral-and-multiplication/diagonal-operators/diagonal-operator-eq-tsum.md) and [its coordinates](../../../operator-theory/integral-and-multiplication/diagonal-operators/repr-diagonal-operator-apply.md).
- [Picard criterion](../../../operator-theory/compact-and-fredholm/ill-posed-problems-and-regularization/regularization-of-ill-posed-linear-equations/picard-criterion.md) for positive times only.
- Comparison with a [convergent geometric series](../../../sequences-and-series/convergence/limits-of-specific-sequences-and-partial-sums/geometric-series-convergence.md) and the necessary decay of terms of a convergent series.

## Related topics

- [Loss of continuous dependence for backward heat flow at zero](../../../operator-theory/compact-and-fredholm/ill-posed-problems-and-regularization/ill-posed-equations-and-spectral-regularization/backward-heat-discontinuity-at-zero.md) varies the data at a fixed time on the line. Here one interval profile is fixed and the time varies.

## Expansion

Separate the fixed-time range test from the two strict comparisons with the
limit inferior. Include sparse coefficients and the identity at time zero.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=220), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026), §6.1.1, (6.1.5)–(6.1.9), printed pp. 209–210 (not read; unverified), for the interval equation, Dirichlet conditions, sine modes and coefficients.
- C. Clason, *Regularization of Inverse Problems*, arXiv:2001.00617v2 (2021), §3.2, Theorem 3.10, (3.13)–(3.14), p. 23 (not read; unverified), for Picard's criterion. The heat range test, unique preimage and lifetime formula are derived here.
