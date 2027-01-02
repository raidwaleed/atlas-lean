# The Jacobi orthogonal and unitary ensembles of two Wishart matrices

Let $p \ge 1$, $m \ge p$ and $n \ge p$ be integers, and let $\beta \in \{1, 2\}$. Let $X$ be a random $m \times p$ matrix and $Y$ a random $n \times p$ matrix. All entries of $X$ and $Y$ are independent. For $\beta = 1$ they are real with law $N(0, 1)$. For $\beta = 2$ they are complex, and their real and imaginary parts are independent with law $N(0, 1/2)$. Put $A = X^*X$ and $B = Y^*Y$, where $*$ is the conjugate transpose. Then almost surely $A + B$ is invertible and $A(A + B)^{-1}$ has $p$ distinct eigenvalues, which lie in the open interval $(0, 1)$. The increasing eigenvalues $\lambda_1 < \dots < \lambda_p$ have the joint density

$$
\frac1Z \prod_{i=1}^p x_i^{\beta(m - p + 1)/2 - 1}\,(1 - x_i)^{\beta(n - p + 1)/2 - 1} \prod_{1 \le i < j \le p} (x_j - x_i)^\beta
$$

on the set $0 < x_1 < \dots < x_p < 1$, with respect to Lebesgue measure, where $Z \in (0, \infty)$ is a constant that depends on $\beta$, $p$, $m$ and $n$, and the empty product, for $p = 1$, is $1$.

This law is called the Jacobi orthogonal ensemble for $\beta = 1$ and the Jacobi unitary ensemble for $\beta = 2$.

## Expansion

Let $F = \mathbb R$ for $\beta = 1$ and $F = \mathbb C$ for $\beta = 2$. Let $\mathcal H$ be the real vector space of the $p \times p$ matrices $M$ over $F$ with $M^* = M$, with Lebesgue measure $dM$, let $\mathcal P \subset \mathcal H$ be the open set of the positive definite matrices, and let $\delta = 1 + \beta(p - 1)/2$. The dimension of $\mathcal H$ is $p\,\delta$. For matrices $M, N \in \mathcal H$ write $M < N$ if $N - M \in \mathcal P$.

*A determinant.* For $g \in GL_p(F)$ the linear map $M \mapsto g M g^*$ of $\mathcal H$ has determinant of absolute value $|\det g|^{2\delta}$. For a diagonal $g$ with entries $g_1, \dots, g_p > 0$ the determinant is $\prod_i g_i^2 \prod_{i < j} (g_i g_j)^\beta$, which has this value. For $g^* g = I$ the map preserves the norm $(\operatorname{tr} M^2)^{1/2}$. The general case follows from the singular value decomposition of $g$.

*The density of $A$.* Almost surely $A \in \mathcal P$, because $\det(X^*X)$ is a nonzero polynomial in the real coordinates of $X$. Let $\nu(S)$ be the Lebesgue measure of the set of the $m \times p$ matrices $x$ over $F$ with $x^*x \in S$, for Borel sets $S \subseteq \mathcal P$. It is finite for compact $S$, since $\operatorname{tr}(x^*x)$ is the square of the Euclidean norm of $x$. The measure $\nu$ is not zero, since $x^*x \in \mathcal P$ for almost every $x$. The substitution $x = y g^*$ gives $\nu(g S g^*) = |\det g|^{\beta m}\,\nu(S)$. So the two measures

$$
\det(M)^{-\beta m/2}\,d\nu(M) \qquad \text{and} \qquad \det(M)^{-\delta}\,dM
$$

on $\mathcal P$ are invariant under all maps $M \mapsto g M g^*$. The group $GL_p(F)$ acts transitively on $\mathcal P$, as $M = M^{1/2} I (M^{1/2})^*$, and the stabiliser of $I$ is the compact group $K$ of the $g$ with $g g^* = I$. The map $gK \mapsto g g^*$ is a homeomorphism from $GL_p(F)/K$ onto $\mathcal P$, with inverse $M \mapsto M^{1/2} K$. Both groups are unimodular: $K$ is compact, and $|\det g|^{-\beta p}\,dg$ is a Haar measure on $GL_p(F)$ that is invariant on both sides. So a nonzero invariant Radon measure on $\mathcal P$ is unique up to a positive factor. Hence $\nu$ has the density $c \det(M)^{\beta m/2 - \delta}$ for some $c \in (0, \infty)$. The density of $X$ at $x$ is proportional to $e^{-\beta \operatorname{tr}(x^*x)/2}$, so the density of $A$ on $\mathcal P$ is proportional to $\det(M)^{\beta m/2 - \delta}\,e^{-\beta \operatorname{tr}(M)/2}$. For $B$ the same holds with $n$ in place of $m$.

*The matrix $R$.* Let $S = A + B$ and $R = S^{-1/2} A S^{-1/2}$. Then $0 < R < I$, and $A S^{-1} = S^{1/2} R S^{-1/2}$ has the eigenvalues of $R$. In the joint density of $(A, B)$ replace $B$ by $S - A$ for fixed $A$, and then $A$ by $S^{1/2} R S^{1/2}$ for fixed $S$. The second substitution contributes the factor $\det(S)^{\delta}$ by the first step with $g = S^{1/2}$. So $(S, R)$ has a density proportional to

$$
\det(S)^{\delta}\,\big(\det(S) \det(R)\big)^{\beta m/2 - \delta}\,\big(\det(S) \det(I - R)\big)^{\beta n/2 - \delta}\,e^{-\beta \operatorname{tr}(S)/2} \qquad (S \in \mathcal P,\ 0 < R < I).
$$

This is a function of $S$ times a function of $R$. So $R$ has the density $C \det(R)^{\beta m/2 - \delta} \det(I - R)^{\beta n/2 - \delta}$ on $\{0 < R < I\}$, with $C \in (0, \infty)$.

*The eigenvalues.* The Gaussian orthogonal ($\beta = 1$) or unitary ($\beta = 2$) ensemble of size $p$ has a density proportional to $e^{-\beta p \operatorname{tr}(M^2)/4}$ with respect to $dM$. Its eigenvalue density, applied to $h(\lambda)\,e^{\beta p (\lambda_1^2 + \dots + \lambda_p^2)/4}$ for a Borel function $h \ge 0$ of the increasing eigenvalues $\lambda(M)$, gives

$$
\int_{\mathcal H} h(\lambda(M))\,dM = c' \int_{x_1 < \dots < x_p} h(x) \prod_{i < j} (x_j - x_i)^\beta\,dx
$$

with a constant $c' \in (0, \infty)$, and Lebesgue almost every $M \in \mathcal H$ has $p$ distinct eigenvalues. Take for $h$ the density of $R$, written in the eigenvalues, times a test function. Since $\beta m/2 - \delta = \beta(m - p + 1)/2 - 1$, and likewise for $n$, this is the stated density. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the book of Anderson, Guionnet and Zeitouni for the eigenvalue density of the Jacobi ensembles, and in Muirhead's book for the real case, compare the statement with them, the exponents included, and give the places.

## Depends on

- [Gaussian (normal) distribution on the real line](../../distributions/continuous/gaussian-and-log-normal-laws/normal-distribution-on-the-real-line/gaussian-distribution-on-the-real-line.md)

## Proof depends on

- [Joint eigenvalue density of the Gaussian orthogonal and unitary ensembles](../../high-dimensional-probability/random-matrices/wigner-s-semicircle-law/spectral-laws-and-dyson-bm/gaussian-ensembles-joint-eigenvalue-density.md)
- [Integration over quotients of locally compact groups](../../../MeasureTheory/haar-measure/integration-over-quotients-of-locally-compact-groups.md): the invariant Radon measure on a homogeneous space is unique up to a positive factor.
- [Locally finite measures on σ-compact pseudometrizable spaces are regular](../../../MeasureTheory/measures/regular-measures/outer-regularity-of-lebesgue-measure/of-sigma-compact-space-of-is-locally-finite-measure.md): the two measures on $\mathcal P$ are Radon measures.
- [Pushforward of Haar measure by an invertible linear map](../../../Analysis/harmonic-analysis/modulation-spaces-and-uncertainty/linear-pushforward-of-haar-measure.md)
- [Tonelli's theorem for iterated integrals](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/lintegral-lintegral-swap.md)
- [Nonzero polynomials over nondiscrete fields have Haar-null zero sets](../../../MeasureTheory/lebesgue-measure/null-sets/zero-sets-of-polynomials/measure-set-of-eval-eq-zero-of-ne-zero.md)
- [Spectral theorem for Hermitian matrices](../../../LinearAlgebra/eigenvalues-and-canonical-forms/canonical-and-normal-forms-of-matrices/spectral-theorem-for-hermitian-matrices.md): for the square root of a positive definite matrix.
- [Real singular value decomposition](../../../LinearAlgebra/matrix-decompositions/singular-values-svd-and-polar-decomposition/singular-value-decomposition/singular-value-decomposition-theorem/real-singular-value-decomposition.md)
- [Singular value decomposition of a complex matrix](../../../LinearAlgebra/matrix-decompositions/singular-values-svd-and-polar-decomposition/singular-value-decomposition/singular-value-decomposition-theorem/complex-singular-value-decomposition.md)

## Related topics

- [Wachter's limit law for MANOVA matrices](../sample-covariance-spectra/wachter-limit-law-for-manova-matrices.md): the almost sure limit of the empirical spectral distribution of the same matrix in the real case, as $p \to \infty$ with $p/m$ and $p/n$ tending to limits in $(0,1)$.
- [Wishart law of the sample covariance matrix](../../multivariate-and-nonparametric-statistics/multivariate-normal-sampling-theory/wishart-law-of-the-sample-covariance.md): the density of a real Wishart matrix with its constant.

## Sources

- G. W. Anderson, A. Guionnet, and O. Zeitouni, *An Introduction to Random Matrices*, Cambridge Studies in Advanced Mathematics 118, Cambridge University Press (2010), [Cambridge University Press](https://doi.org/10.1017/CBO9780511801334) (not read; unverified).
- R. J. Muirhead, "Aspects of Multivariate Statistical Theory", *Wiley*, 1982, <https://doi.org/10.1002/9780470316559> (not read; unverified).
