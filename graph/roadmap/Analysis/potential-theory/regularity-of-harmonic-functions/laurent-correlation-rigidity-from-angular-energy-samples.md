# Laurent correlation rigidity from angular energy samples

Let $0\lt r_0\lt r_1\lt\infty$ and $A=\{z\in\mathbb C:r_0\lt |z|\lt r_1\}$. Let $u\colon A\to\mathbb R^d$ have $d\ge1$ single-valued harmonic components. For $z=x+iy$ write

$$
W(z)=u_x(z)-i u_y(z)=\sum_{n\in\mathbb Z}a_nz^n,\qquad
E(z)=|u_x(z)|^2+|u_y(z)|^2=\|W(z)\|^2.
$$

The $a_n\in\mathbb C^d$ are the Laurent coefficients of the holomorphic complex gradient. Use $\langle v,w\rangle=\sum_{\ell=1}^d\overline{v_\ell}w_\ell$, conjugate-linear in the first argument. The pointwise Dirichlet energy density $E$ has no factor of one half.

For every integer $k$ and $r_0\lt r\lt r_1$, the angular Fourier coefficient is

$$
\widehat E_k(r)=\frac1{2\pi}\int_0^{2\pi}E(re^{i\theta})e^{-ik\theta}\,d\theta
=\sum_{n\in\mathbb Z}\langle a_n,a_{n+k}\rangle r^{2n+k}.
$$

For $k\ge0$ the function

$$
G_k(s)=\sum_{n\in\mathbb Z}\langle a_n,a_{n+k}\rangle s^n
$$

is holomorphic on $r_0^2\lt |s|\lt r_1^2$. It vanishes identically there if and only if every coefficient in this series vanishes.

Fix an integer $m\ge0$ and a set of radii $D\subseteq(r_0,r_1)$ having an accumulation point strictly inside $(r_0,r_1)$. The following are equivalent:

1. For every $r\in D$, $\widehat E_k(r)=0$ whenever $|k|>m$.
2. For all integers $n,j$ with $|j-n|>m$, $\langle a_n,a_j\rangle=0$.
3. For every $r\in(r_0,r_1)$, $\widehat E_k(r)=0$ whenever $|k|>m$.

This bandwidth condition concerns the angular variation, not just the mean. One circle alone does not suffice. For $r_0\lt\rho\lt r_1$ and real $0\lt a\lt\rho/r_1$, the scalar complex gradient

$$
W(z)=\frac{z/\rho-a}{1-az/\rho}
$$

comes from a single-valued real harmonic function, has $|W|^2=1$ on $|z|=\rho$ and has infinitely many nonzero Laurent coefficients. Its energy has no finite bandwidth valid on all the circles.

## Depends on

- [Is Harmonic On](../uniqueness-and-growth-of-harmonic-functions/amr22-problem3027/is-harmonic-on.md)
- [Analyticity of the complex gradient of a harmonic function](../harmonic-functions-in-the-plane/analyticity-of-the-complex-gradient.md)
- [Laurent expansion on an annulus](../../complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/laurent-expansion.md)
- [Parseval's identity on the circle](../../harmonic-analysis/fourier-series/convergence-of-fourier-series/parseval-identity-on-the-circle.md), for the Fourier normalization.

## Proof depends on

- [Cauchy–Schwarz inequality in an inner product space](../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md)
- [Interval integrals under uniform convergence](../../ordinary-differential-equations/existence-and-uniqueness-of-solutions/picard-iteration/euler-polygons-and-the-peano-theorem/interval-integrals-under-uniform-convergence.md)
- [Interval Fourier coefficients of a complex exponential](../../harmonic-analysis/fourier-series/fourier-coefficients/riemann-lebesgue-lemma/interval-fourier-series-of-a-complex-exponential.md)
- [Locally uniform limits of holomorphic functions are holomorphic](../../complex-analysis/cauchy-theory/locally-uniform-limit-of-holomorphic.md)
- [Identity theorem for analytic functions](../../complex-analysis/cauchy-theory/identity-theorem-for-analytic-functions.md)
- [Blaschke factors](../../complex-analysis/analytic-function-spaces/fibers-of-infinite-blaschke-products/blaschke-factor.md): the example uses $-b_a(z/\rho)$.
- [Uniform convergence of the complex geometric series on closed subdiscs](../../sequences-and-series/convergence/limits-of-specific-sequences-and-partial-sums/uniform-convergence-of-the-complex-geometric-series.md)
- [A holomorphic function on an open disc has a primitive](../../complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/argument-principle/square-roots-of-meromorphic-functions/primitive-on-an-open-disc.md)
- [Harmonicity of the real and imaginary parts of a holomorphic function](../harmonic-functions-in-the-plane/harmonicity-of-real-and-imaginary-parts.md)
- [Complex differentiability implies the Cauchy–Riemann equations](../../complex-analysis/cauchy-theory/cauchy-riemann-equations/cauchy-riemann-equations-at-a-point.md)

## Expansion

- Estimate the two Laurent tails on compact subannuli and recover each coefficient of $G_k$ by integration on a circle in the squared annulus.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=237), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026), §6.4.1, (6.4.7)–(6.4.9), printed p. 227 (not read; unverified), and the opening remark on the annulus, printed p. 228 (not read; unverified), for harmonic functions on an annulus in polar coordinates.
- The correlation criterion and the one-circle counterexample are derived here.
