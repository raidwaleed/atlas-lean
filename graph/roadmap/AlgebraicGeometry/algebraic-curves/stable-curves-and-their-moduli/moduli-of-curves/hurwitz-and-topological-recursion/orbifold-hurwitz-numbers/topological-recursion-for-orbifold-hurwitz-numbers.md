# Topological recursion for orbifold Hurwitz numbers

Let $r\ge2$ be an integer. The case $r=1$, for simple Hurwitz numbers, is not part of this statement; it is the subject of the page on the [Lambert spectral curve](../lambert-spectral-curve-and-simple-hurwitz-recursion.md).

The *$r$-orbifold Lambert curve* is the [spectral curve](../eynard-orantin-spectral-curve.md) on the slit plane $\Sigma=\mathbb C\setminus\{te^{i\pi/r}:t\ge0\}$ with

$$
x(z)=\log z-z^r,\qquad y(z)=z^r,\qquad B(z_1,z_2)=\frac{dz_1\,dz_2}{(z_1-z_2)^2},
$$

where $\log$ is a branch of the logarithm on $\Sigma$, so that $x$ and $y$ are holomorphic functions on $\Sigma$. Then $dx=\frac{1-rz^r}z\,dz$, and $X=e^{x}=ze^{-z^r}$ does not depend on the branch. The zeros of $dx$ are the $r$ points $a$ with $a^r=\frac1r$, whose arguments are multiples of $2\pi/r$, so that they lie in $\Sigma$; they are simple, and $dy\ne0$ there. The function $X$ is a coordinate on $\mathbb C$ near $z=0$.

For $g\ge0$ and $n\ge1$ with $2g-2+n>0$ let $\omega_{g,n}$ be the correlators that the [Eynard–Orantin topological recursion](../eynard-orantin-topological-recursion.md) gives for this curve, with the sign of the recursion kernel fixed there. Each of them is rational: $\omega_{g,n}=f\,dz_1\cdots dz_n$ for a rational function $f$ of $z_1,\dots,z_n$ whose poles lie on the hyperplanes $z_i=a$ with $a^r=\frac1r$. So $\omega_{g,n}$ extends to the complement of these hyperplanes in $\mathbb C^n$, does not depend on the slit or on the branch of the logarithm, and is holomorphic near $z_1=\dots=z_n=0$, where, with $X_i=X(z_i)$,

$$
\omega_{g,n}(z_1,\dots,z_n)=\sum_\mu\frac{H_g^{[r]}(\mu)}{\big(2g-2+n+\frac{|\mu|}r\big)!}\prod_{i=1}^n\mu_iX_i^{\mu_i}\,\frac{dX_i}{X_i}.
$$

The sum is over the tuples $\mu=(\mu_1,\dots,\mu_n)$ of positive integers whose sum $|\mu|$ is divisible by $r$, and $H_g^{[r]}(\mu)$ is the [$r$-orbifold Hurwitz number](orbifold-hurwitz-numbers.md).

## Depends on

- [Orbifold Hurwitz numbers](orbifold-hurwitz-numbers.md)
- [Eynard–Orantin spectral curve](../eynard-orantin-spectral-curve.md)
- [Eynard–Orantin topological recursion](../eynard-orantin-topological-recursion.md)

## Proof depends on

- [Eynard–Orantin topological recursion](../eynard-orantin-topological-recursion.md), for the form of the recursion kernel, through which the correlators are rational
- [Quasi-polynomiality of orbifold Hurwitz numbers](quasi-polynomiality-of-orbifold-hurwitz-numbers.md)
- [Goulden–Jackson cut-and-join operator and PDE for Hurwitz numbers](../goulden-jackson-cut-and-join-equation.md)

## Expansion

First compare the curve and the signs with Theorem 1 of the cited paper, whose recursion may be normalised differently. A good expansion has a page for each of these steps:

- the cut-and-join equation for the orbifold numbers, which has the same operator as for simple Hurwitz numbers and the initial value $\exp(p_r/r)$;
- the principal parts of the generating differentials at the zeros of $dx$, which quasi-polynomiality determines up to finitely many coefficients;
- the passage from the cut-and-join equation to the residue recursion.

## Related topics

- [Lambert spectral curve and topological recursion for simple Hurwitz numbers](../lambert-spectral-curve-and-simple-hurwitz-recursion.md), on the curve and the numbers for $r=1$, which this page leaves out; the formula there is the one above with $r=1$, with the same recursion kernel and the same sign

## Sources

- N. Do, O. Leigh, and P. Norbury, *Orbifold Hurwitz numbers and Eynard–Orantin invariants*, Math. Res. Lett. 23 (2016), pp. 1281–1327, [https://doi.org/10.4310/MRL.2016.v23.n5.a3](https://doi.org/10.4310/MRL.2016.v23.n5.a3), Theorem 1.
- The rationality of the correlators and their independence of the slit and of the branch are derived here.
