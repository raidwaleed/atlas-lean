# All dissipative real logarithms in dimension two and every finite branch count

Let $C$ be a real $2\times2$ matrix of spectral radius less than one. Write
$\operatorname{sym}M=(M+M^\top)/2$, let $I$ be the identity and use the Euclidean operator
norm. The following list gives exactly the real matrices $L$ for which

$$
e^L=C,\qquad \operatorname{sym}L\preceq0,
$$

where the inequality means negative semidefiniteness. For a labeled Gaussian transition
$N(Bx,Q)$ with real $B$ of spectral radius less than one and $Q=Q^\top>0$, use the
[stationary whitening](stationary-whitening-for-gaussian-embeddings-with-possibly-singular-noise.md)
$C=S^{-1/2}BS^{1/2}$. Each retained logarithm gives one embedding and every embedding
occurs. The symmetric-part tests use these coordinates, not an arbitrary eigenbasis of $B$.

**Singular matrix.** If $\det C=0$, there is no logarithm.

**Distinct real eigenvalues.** If either eigenvalue is negative, the list is empty.
For $\lambda_1,\lambda_2>0$ the only candidate is

$$
P=\frac{C-\lambda_2 I}{\lambda_1-\lambda_2},\qquad
L=(\log\lambda_1)P+(\log\lambda_2)(I-P).
$$

**Repeated real eigenvalue, nonscalar matrix.** Write $C=\lambda I+N$ with
$N^2=0$ and $N\ne0$. For $\lambda<0$ the list is empty. For $\lambda>0$ the only
candidate is $L=(\log\lambda)I+N/\lambda$.

In both nonscalar real-root cases the candidate has negative trace. Retain it exactly
when $\det(\operatorname{sym}L)\ge0$.

**Nonreal eigenvalues.** Write the eigenvalues as $r e^{\pm i\theta}$ with $0 < r < 1$
and $0<\theta<\pi$. Put

$$
h=-\log r,\qquad J=\frac{C/r-(\cos\theta)I}{\sin\theta},\qquad
s=\|\operatorname{sym}J\|.
$$

Then $J^2=-I$. Take $L=-hI+\omega J$ with $\omega=\theta+2\pi k$ for exactly those
integers $k$ satisfying $s|\omega|\le h$. If $s=0$ all integers work. Otherwise the range is

$$
\left\lceil\frac{-h/s-\theta}{2\pi}\right\rceil\le k\le
\left\lfloor\frac{h/s-\theta}{2\pi}\right\rfloor,
$$

with no solutions if the lower bound exceeds the upper bound.

**Nonzero scalar matrix.** Write $C=\sigma rI$ with $0 < r < 1$, $\sigma\in\{1,-1\}$
and $h=-\log r$. Include $-hI$ exactly when $\sigma=1$. All remaining logarithms on the
list are $L=-hI+\omega J$, where $J$ is any real matrix with $J^2=-I$ and
$\omega\|\operatorname{sym}J\|\le h$. Use positive frequencies $2\pi,4\pi,\ldots$
for $\sigma=1$ and $\pi,3\pi,\ldots$ for $\sigma=-1$. Both orientations of $J$ are
included, without counting any logarithm twice.

In the nonreal and rotational scalar cases the instantaneous covariance $D$ of the
embedding has rank one exactly when $|\omega|\|\operatorname{sym}J\|=h$ and full rank
for strict inequality. For every integer $n\ge0$ there exist a real $2\times2$ matrix
$B$ with $\|B\|<1$ and $BB^\top\ne B^\top B$, and a real symmetric positive definite
$Q$, for which the transition $N(Bx,Q)$ has exactly $n$ embeddings.

## Depends on

- [Stationary whitening for Gaussian embeddings with possibly singular noise](stationary-whitening-for-gaussian-embeddings-with-possibly-singular-noise.md)
- [Exponential of a complex square matrix](../../../complex-analysis/differential-equations-in-the-complex-domain/matrix-exponential.md)

## Proof depends on

- [Cayley–Hamilton theorem for endomorphisms of finite free modules](../../../../LinearAlgebra/eigenvalues-and-canonical-forms/characteristic-polynomials-traces-and-newton-identities/characteristic-polynomials-and-the-cayley-hamilt/cayley-hamilton-theorem/aeval-self-charpoly.md)
- [Spectral theorem for Hermitian matrices](../../../../LinearAlgebra/eigenvalues-and-canonical-forms/canonical-and-normal-forms-of-matrices/spectral-theorem-for-hermitian-matrices.md)
- [The Stein equation: series solution and uniqueness](../../../ordinary-differential-equations/stability-and-bifurcation/stability-of-linear-systems/stein-equation-series-solution-and-uniqueness.md)

## Expansion

Separate the real logarithms of nonscalar matrices from those of scalar matrices.
Distinguish the rank test at equality from the count of admissible integer branches.

## Related topics

- [Existence of matrix logarithms](../../../ordinary-differential-equations/periodic-linear-systems-and-floquet-theory/matrix-logarithm-existence.md)

## Sources

The classification, rank test and realization of every finite count are derived here.
