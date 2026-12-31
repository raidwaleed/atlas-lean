# Optimal pulsed transport prefactors and the exact rational threshold

On complex $L^2(\mathbb T)$ with normalized arclength on $\mathbb T=\mathbb R/\mathbb Z$, fix $0 < r < 1$, $0 < \delta < 1$ and $\alpha\in\mathbb R$. Use the gate $I=[0,\delta)$ modulo one, the profile rotation $(R_\alpha f)(x)=f(x+\alpha)$ and multiplication $M_w f=wf$ for an essentially bounded weight $w$. Set $T=M_{r^{\mathbf 1_I}}R_\alpha$ and

$$
m_n=\operatorname*{ess\,inf}_{x\in\mathbb T}\sum_{i=0}^{n-1}\mathbf 1_I(x+i\alpha),\qquad m_0=0.
$$

For real $a$ let $C(a)=\sup_{n\ge 0}r^{-na}\|T^n\|$. When finite this is the least constant in $\|T^n\|\le C(a)r^{na}$ for all integers $n\ge 0$. These are operator norms, not squared norms.

**Irrational shifts.** If $\alpha$ is irrational, the limiting log norm per step is $\delta\log r$. The prefactor $C(\delta)$ is finite if and only if $\delta\equiv k\alpha\pmod 1$ for an integer $k$. In this case $k$ is unique and nonzero. Write $s=\operatorname{sgn}(k)$ and take

$$
J=\begin{cases}
\{1,\ldots,k\},&k>0,\\
\{k+1,\ldots,0\},&k < 0.
\end{cases}
$$

With $\{u\}=u-\lfloor u\rfloor$ define

$$
H(x)=s\sum_{j\in J}\{x-j\alpha\},\qquad H_\ell=H(\ell\alpha)\quad(\ell\in J),\qquad
B=1+\max_{\ell\in J}H_\ell-\min_{\ell\in J}H_\ell.
$$

Then $C(\delta)=r^{-B}$. The bounded invertible multiplier $M_{r^H}$ satisfies

$$
T=r^\delta M_{r^H}R_\alpha M_{r^H}^{-1}.
$$

Among all bounded linear operators $A$ with bounded inverse satisfying $T=r^\delta A R_\alpha A^{-1}$, the least condition number $\|A\|\,\|A^{-1}\|$ is $C(\delta)$, attained by $M_{r^H}$.

**Rational shifts.** Let $\alpha=p/q$ in lowest terms, with $p\in\mathbb Z$ and $q$ a positive integer. Put $b=\lfloor q\delta\rfloor$ and $a=b/q$. For $0\le j < q$ the finite counts are

$$
m_j=\min_{0\le\ell < q}\#\{0\le i < j:(\ell+ip)\bmod q < b\},
$$

where the indices are integers and residues lie in $\{0,\ldots,q-1\}$. The rate and optimal prefactor are

$$
\lim_{n\to\infty}\frac{\log\|T^n\|}{n}=a\log r,\qquad
C(a)=r^{-\max_{0\le j < q}(ja-m_j)}.
$$

Uniform exponential decay, meaning $\|T^n\|\le C e^{-\lambda n}$ for some $C < \infty$, $\lambda>0$ and all $n\ge 0$, holds exactly when $q\delta\ge 1$. Below this threshold, including $q=1$, there are nonzero profiles $f$ with $\|T^n f\|_2=\|f\|_2$ for every $n\ge 0$.

## Depends on

- [Normalized Haar measure on the circle](../../../harmonic-analysis/fourier-series/fourier-basis-of-the-circle/normalized-haar.md)
- [Multiplication on complex $L^2$](../../../operator-theory/integral-and-multiplication/multiplication-operators-on-l/lp-mul-clm.md) and [the operator norm](../../../operator-theory/bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md)
- [Essential supremum](../../../../MeasureTheory/lp-spaces/essential-supremum/ess-sup.md), with $\operatorname*{ess\,inf} u=-\operatorname*{ess\,sup}(-u)$

## Proof depends on

- [One-sided visit deficits force an irrational rotation eigenvalue](one-sided-visit-deficits-force-an-irrational-rotation-eigenvalue.md) for the power norm, irrational rate and necessary congruence
- [Rational gate counts for a periodically gated boundary damper](../../optimal-robust-and-adaptive-control/hyperbolic-pde-boundary-stabilization/sharp-decay-of-a-periodically-gated-boundary-damper.md): the minimum number of visits in a complete $q$-step block is $\lfloor q\delta\rfloor$.
- [Weyl's equidistribution criterion](../../../../NumberTheory/diophantine-approximation/uniform-distribution-metric/weyl-criterion.md) and [finite geometric sums](../../../sequences-and-series/convergence/limits-of-specific-sequences-and-partial-sums/geom-sum-eq.md) for density of the positive irrational orbit
- [Isometry of measure-preserving pullback](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/pullback-by-a-measure-preserving-map-is-an-isometry.md)
- [Products](../../../operator-theory/integral-and-multiplication/multiplication-operators-on-l/lp-mul-clm-mul.md) and [norms of multiplication operators](../../../operator-theory/integral-and-multiplication/multiplication-operators-on-l/norm-lp-mul-clm-of-measurable.md)
- [Submultiplicativity of the operator norm](../../../operator-theory/bounded-operators/operator-norms-open-mapping-uniform-boundedness/operator-norm-submultiplicative.md)

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=38), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, original access date 11 December 2026), §2.1.2, (2.1.4)–(2.1.5), printed p. 28 (not read; unverified), for the constant-speed translation between pulses.

The main result is derived here.
