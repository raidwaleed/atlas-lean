# Sharp support and primitive criterion for band limited angular energy

Let $A=\{z\in\mathbb C:r_0\lt |z|\lt r_1\}$ with $0\lt r_0\lt r_1\lt\infty$. Let $d\ge1$ and $m\ge0$ be integers. For a holomorphic map $W\colon A\to\mathbb C^d$ write

$$
W(z)=\sum_{n\in\mathbb Z}a_nz^n,\qquad S=\{n\in\mathbb Z:a_n\ne0\}.
$$

A real primitive means a single-valued harmonic field $u\colon A\to\mathbb R^d$ with $u_x-iu_y=W$ for $z=x+iy$. Such a field exists if and only if $a_{-1}\in\mathbb R^d$. This residue need not vanish. All such fields have the form

$$
u(z)=C+a_{-1}\log|z|+\operatorname{Re}F(z),\qquad
F'(z)=W(z)-a_{-1}/z,
$$

where $F\colon A\to\mathbb C^d$ is holomorphic and $C\in\mathbb R^d$ is constant.

Consider fields for which the angular Fourier coefficients of $E=|u_x|^2+|u_y|^2=\|W\|^2$ vanish at indices $|k|>m$ for every radius in a set with an accumulation point inside $(r_0,r_1)$. The possible supports $S$ are precisely the subsets of unions of at most $d$ integer intervals of the form

$$
\{h,h+1,\ldots,h+m\},\qquad h\in\mathbb Z.
$$

There is no restriction on the positions or separations of the intervals. Every such subset occurs even with independently prescribed positive norms $\|a_n\|$ for $n\in S$. In particular the sharp maximum size is $d(m+1)$.

For prescribed vectors, the support condition alone is insufficient in general. In addition to the real residue condition the exact requirement is $\sum_{\ell=1}^d\overline{(a_n)_\ell}(a_j)_\ell=0$ whenever $|j-n|>m$.

For $m=0$ the possible radial energy densities are exactly

$$
E(r)=\sum_{n\in S} c_n r^{2n},\qquad S\subseteq\mathbb Z,\quad |S|\le d,\quad c_n>0.
$$

Negative exponents are allowed, and the empty sum gives the zero density.

## Depends on

- [Is Harmonic On](../uniqueness-and-growth-of-harmonic-functions/amr22-problem3027/is-harmonic-on.md)
- [Analyticity of the complex gradient of a harmonic function](../harmonic-functions-in-the-plane/analyticity-of-the-complex-gradient.md)
- [Laurent expansion on an annulus](../../complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/laurent-expansion.md)
- [Parseval's identity on the circle](../../harmonic-analysis/fourier-series/convergence-of-fourier-series/parseval-identity-on-the-circle.md), for the Fourier normalization.

## Proof depends on

- [Laurent correlation rigidity from angular energy samples](laurent-correlation-rigidity-from-angular-energy-samples.md)
- [A holomorphic primitive for the nonresidue Laurent terms](../harmonic-functions-in-the-plane/isolated-harmonic-singularities/primitive-of-nonresidue-laurent-terms.md)
- [Interval integrals under uniform convergence](../../ordinary-differential-equations/existence-and-uniqueness-of-solutions/picard-iteration/euler-polygons-and-the-peano-theorem/interval-integrals-under-uniform-convergence.md)
- [Harmonic On Nhd log norm of finrank eq two](../fundamental-solutions-of-the-laplacian/harmonic-on-nhd-log-norm-of-finrank-eq-t.md)
- [Harmonicity of the real and imaginary parts of a holomorphic function](../harmonic-functions-in-the-plane/harmonicity-of-real-and-imaginary-parts.md)
- [Complex differentiability implies the Cauchy–Riemann equations](../../complex-analysis/cauchy-theory/cauchy-riemann-equations/cauchy-riemann-equations-at-a-point.md)
- [Continuous partial derivatives satisfying the Cauchy–Riemann equations give complex differentiability](../../complex-analysis/cauchy-theory/cauchy-riemann-equations/cauchy-riemann-sufficient-condition.md)
- [A function with zero derivative on a region is constant](../../complex-analysis/cauchy-theory/cauchy-riemann-equations/zero-derivative-on-region-is-constant.md)
- [Nonzero pairwise orthogonal vectors in a real or complex inner product space are linearly independent](../../hilbert-spaces/inner-product-spaces-and-their-completions/orthogonal-set-nonzero-linearly-independent.md)

## Expansion

- Separate the real period condition from the existence of a holomorphic primitive of the nonresidue terms.
- Relate separated indices to orthogonal directions, and distinguish the realization of prescribed lengths from the test for prescribed vectors.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=237), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026), §6.4.1, (6.4.7)–(6.4.9), printed p. 227 (not read; unverified), and the opening remark on the annulus, printed p. 228 (not read; unverified), for harmonic functions on an annulus in polar coordinates.
- The support, primitive and radial energy criteria are derived here.
