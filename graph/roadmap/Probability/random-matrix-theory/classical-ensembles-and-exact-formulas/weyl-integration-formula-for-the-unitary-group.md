# Weyl's integration formula for the unitary group

Let $n \ge 1$, let $dU$ be the [Haar measure](../../../MeasureTheory/haar-measure/is-haar-measure.md) of total mass $1$ on the group $U(n)$ of unitary $n \times n$ matrices, and let $f : U(n) \to [0, \infty]$ be a Borel function that is constant on conjugacy classes, that is, $f(VUV^{-1}) = f(U)$ for all $U, V \in U(n)$. For $\theta \in [0, 2\pi)^n$ write $D(\theta)$ for the diagonal matrix with diagonal entries $e^{i\theta_1}, \dots, e^{i\theta_n}$. Then

$$
\int_{U(n)} f(U)\,dU = \frac{1}{(2\pi)^n\,n!} \int_{[0, 2\pi)^n} f(D(\theta)) \prod_{1 \le j < k \le n} \big|e^{i\theta_j} - e^{i\theta_k}\big|^2\,d\theta,
$$

where $d\theta$ is Lebesgue measure and the empty product, for $n = 1$, is $1$.

In particular, let $U$ be a random matrix with law $dU$, and let $e^{i\theta_1}, \dots, e^{i\theta_n}$ with $\theta_j \in [0, 2\pi)$ be its eigenvalues with multiplicity: sort them and apply a uniformly random permutation of the $n$ positions that is independent of $U$. Then $(\theta_1, \dots, \theta_n)$ has the density

$$
\frac{1}{(2\pi)^n\,n!} \prod_{1 \le j < k \le n} \big|e^{i\theta_j} - e^{i\theta_k}\big|^2
$$

with respect to Lebesgue measure on $[0, 2\pi)^n$.

## Expansion

Let $\mathcal H$ be the real vector space of Hermitian $n \times n$ matrices, of dimension $n^2$, with Lebesgue measure $dH$. The map

$$
K(H) = (H - iI)(H + iI)^{-1} = I - 2i\,(H + iI)^{-1}
$$

is a bijection from $\mathcal H$ onto the open set $\mathcal U$ of the unitary matrices that do not have the eigenvalue $1$. It and its inverse $U \mapsto i\,(I + U)(I - U)^{-1}$ are smooth. Let $\mu$ be the measure on $U(n)$ given by

$$
\mu(S) = \int_{\{H \in \mathcal H\,:\,K(H) \in S\}} \det(I + H^2)^{-n}\,dH .
$$

*The measure $\mu$ is invariant under left translations.* Put $R(H) = (H - iI)^{-1}$. Then $R(H)^* = (H + iI)^{-1}$ and $|\det R(H)|^2 = \det(I + H^2)^{-1}$, and the derivative of $K$ at $H$ in the direction $M \in \mathcal H$ satisfies

$$
K(H)^*\,DK(H)[M] = 2i\,R(H)\,M\,R(H)^* .
$$

Let $V \in U(n)$, and let $\varphi(H) = K^{-1}(V K(H))$ for the $H$ with $V K(H) \in \mathcal U$. The other $H$ are the zeros of $\det\big(V(H - iI) - (H + iI)\big)$, a polynomial in the $n^2$ real coordinates of $H$ with complex coefficients. It is not the zero polynomial: otherwise $\det(VU - I) = 0$ for every $U \in \mathcal U$, hence for every $U \in U(n)$, because $\mathcal U$ is dense in $U(n)$, and this is false for $U = -V^{-1}$. So its real part or its imaginary part is not the zero polynomial, and these $H$ form a Lebesgue null set. The map $\varphi$ is injective, and its image is the set of the $H$ with $V^{-1} K(H) \in \mathcal U$, whose complement is a null set by the same argument. Since $V$ is constant, differentiating $K(\varphi(H)) = V K(H)$ gives $K(\varphi(H))^*\,DK(\varphi(H))[D\varphi(H)[M]] = K(H)^*\,DK(H)[M]$. So

$$
D\varphi(H)[M] = g M g^* \qquad \text{with} \qquad g = R(\varphi(H))^{-1} R(H).
$$

The linear map $M \mapsto g M g^*$ of $\mathcal H$ has determinant of absolute value $|\det g|^{2n}$. This is clear for a diagonal $g$ with positive entries, and for a unitary $g$ the map preserves the norm $(\operatorname{tr} M^2)^{1/2}$; the general case follows from the singular value decomposition of $g$. Hence $|\det D\varphi(H)|\,\det(I + \varphi(H)^2)^{-n} = \det(I + H^2)^{-n}$, and the change of variables $\varphi$ shows that $\mu(V^{-1} S) = \mu(S)$ for every Borel set $S$.

*The integral of $f$ for $\mu$.* The Gaussian unitary ensemble of size $n$ has a density proportional to $e^{-n \operatorname{tr}(H^2)/2}$ with respect to $dH$. Its eigenvalue density, applied to $h(\lambda)\,e^{n (\lambda_1^2 + \dots + \lambda_n^2)/2}$ for a Borel function $h \ge 0$ of the increasing eigenvalues $\lambda_1 \le \dots \le \lambda_n$ of $H$, gives

$$
\int_{\mathcal H} h(\lambda(H))\,dH = c \int_{x_1 < \dots < x_n} h(x) \prod_{j < k} (x_k - x_j)^2\,dx
$$

with a constant $c \in (0, \infty)$. If $H = W \operatorname{diag}(\lambda_1, \dots, \lambda_n)\,W^*$ with $W$ unitary, then $K(H) = W \operatorname{diag}(K(\lambda_1), \dots, K(\lambda_n))\,W^*$ with $K(x) = (x - i)/(x + i)$ for real $x$, so $f(K(H))$ is a function of $\lambda(H)$. Substitute $x_j = -\cot(\theta_j/2)$ with $0 < \theta_j < 2\pi$, which is increasing in $\theta_j$. Then $K(x_j) = e^{i\theta_j}$, $dx_j = \tfrac12 (1 + x_j^2)\,d\theta_j$ and

$$
\big|e^{i\theta_j} - e^{i\theta_k}\big|^2 = \frac{4\,(x_j - x_k)^2}{(1 + x_j^2)(1 + x_k^2)} .
$$

The powers of $1 + x_j^2$ cancel, because each $x_j$ occurs in $n - 1$ of these fractions, and

$$
\int f\,d\mu = c\,2^{-n^2} \int_{0 < \theta_1 < \dots < \theta_n < 2\pi} f(D(\theta)) \prod_{j < k} \big|e^{i\theta_j} - e^{i\theta_k}\big|^2\,d\theta .
$$

The integrand is a symmetric function of $\theta$, since permutation matrices are unitary. So the last integral is $1/n!$ times the integral over $[0, 2\pi)^n$.

*The constant.* By the Vandermonde determinant the product is $\big|\det\big(e^{i(j - 1)\theta_k}\big)_{j,k}\big|^2$. When it is expanded over pairs of permutations, the orthogonality of the exponentials leaves $n!$ terms, each with integral $(2\pi)^n$. So the integral of the product over $[0, 2\pi)^n$ is $(2\pi)^n\,n!$. In particular $\mu$ is finite and not zero. Finite Borel measures on the compact metric space $U(n)$ are regular, so by the uniqueness of Haar measure $\mu$ is a constant multiple of $dU$, and the case $f = 1$ determines the constant.

*The density.* Let $h : [0, 2\pi)^n \to [0, \infty]$ be a Borel function, and let $f(U)$ be the mean of $h$ over the $n!$ orders of the arguments of the eigenvalues of $U$. This is a Borel function of $U$: the number of eigenvalues on a closed arc is an upper semicontinuous function of $U$, so the arguments in increasing order are Borel functions of $U$. It is constant on conjugacy classes, and the expected value of $h(\theta_1, \dots, \theta_n)$ is $\int f(U)\,dU$. The formula and the symmetry of the product turn this into the integral of $h$ against the stated density. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the book of Anderson, Guionnet and Zeitouni for Weyl's formula for the unitary group, compare the statement with it and give the place.

## Depends on

- [Haar measure](../../../MeasureTheory/haar-measure/is-haar-measure.md)

## Proof depends on

- [Joint eigenvalue density of the Gaussian orthogonal and unitary ensembles](../../high-dimensional-probability/random-matrices/wigner-s-semicircle-law/spectral-laws-and-dyson-bm/gaussian-ensembles-joint-eigenvalue-density.md)
- [Changing variables for a nonnegative integrand](../../../Analysis/real-functions/multivariable-calculus/integration-in-several-variables/the-jacobian-change-of-variables-formula/changing-variables-for-a-nonnegative-integrand.md)
- [Nonzero polynomials over nondiscrete fields have Haar-null zero sets](../../../MeasureTheory/lebesgue-measure/null-sets/zero-sets-of-polynomials/measure-set-of-eval-eq-zero-of-ne-zero.md)
- [Singular value decomposition of a complex matrix](../../../LinearAlgebra/matrix-decompositions/singular-values-svd-and-polar-decomposition/singular-value-decomposition/singular-value-decomposition-theorem/complex-singular-value-decomposition.md)
- [Spectral theorem for Hermitian matrices](../../../LinearAlgebra/eigenvalues-and-canonical-forms/canonical-and-normal-forms-of-matrices/spectral-theorem-for-hermitian-matrices.md)
- [Vandermonde determinant](../../../Algebra/zeros-of-polynomials/l1-norm-and-root-bounds-for-polynomials/graph-products-of-root-distances/vandermonde-determinant.md)
- [Orthonormality of the circle characters](../../../Analysis/harmonic-analysis/fourier-series/fourier-basis-of-the-circle/orthonormal.md)
- [The unitary group is compact](../../../GroupTheory/linear-groups/orthogonal-and-unitary-groups/is-compact-unitary-group.md)
- [Locally finite measures on σ-compact pseudometrizable spaces are regular](../../../MeasureTheory/measures/regular-measures/outer-regularity-of-lebesgue-measure/of-sigma-compact-space-of-is-locally-finite-measure.md)
- [Uniqueness of regular left-invariant measures up to a scalar](../../../MeasureTheory/haar-measure/existence-and-uniqueness-of-haar-measure/is-mul-left-invariant-eq-smul-of-regular.md)

## Related topics

- [Weyl integration formula for SU(2)](../../../RepresentationTheory/lie-and-topological-representations/representations-of-compact-groups/representations-of-su2-and-so3/su2-weyl-integration.md)
- [Circular beta-ensemble, CMV matrices, and Prüfer phases](../../high-dimensional-probability/random-matrices/wigner-s-semicircle-law/log-correlated-characteristic-polynomials/circular-beta-ensemble-and-prufer-phases.md): the densities proportional to the product above with exponent $\beta > 0$ in place of $2$.

## Sources

- G. W. Anderson, A. Guionnet, and O. Zeitouni, *An Introduction to Random Matrices*, Cambridge Studies in Advanced Mathematics 118, Cambridge University Press (2010), [Cambridge University Press](https://doi.org/10.1017/CBO9780511801334) (not read; unverified).
- H. Weyl, *The Classical Groups: Their Invariants and Representations*, Princeton University Press, 1939 (not read; unverified).
