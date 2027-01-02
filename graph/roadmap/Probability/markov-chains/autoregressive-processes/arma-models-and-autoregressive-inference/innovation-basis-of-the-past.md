# Innovation basis of the past orthogonal to the remote past

Let $(X_t)_{t\in\mathbb Z}$ be a centered weakly stationary process on a probability space with values in
$\mathbb K=\mathbb R$ or $\mathbb C$: each $X_t$ is square integrable with mean zero and
$\mathbb E[X_t\overline{X_s}]$ depends only on $t-s$.
In $L^2$ let $M_t$ be the closed $\mathbb K$-linear span of $\{X_s:s\le t\}$,
$M_{-\infty}=\bigcap_{s\in\mathbb Z} M_s$ and $P_M$ the orthogonal projection onto a closed subspace $M$.
Write $Z_t=X_t-P_{M_{t-1}}X_t$ and suppose $\sigma=\|Z_0\|_2>0$.

Fix $t\in\mathbb Z$. The sequence $e_j=Z_{t-j}/\sigma$, $j=0,1,\ldots$, is an orthonormal basis of

$$
N_t=M_t\ominus M_{-\infty}=M_t\cap M_{-\infty}^{\perp}.
$$

That is, these vectors are pairwise orthogonal, have norm one and have closed linear span $N_t$.
For every $Y\in M_t$, the projection and its squared norm are given by

$$
P_{N_t}Y=\sum_{j=0}^{\infty}\mathbb E[Y\overline{e_j}]\,e_j
\quad\text{in }L^2,\qquad
\|P_{N_t}Y\|_2^2=\sum_{j=0}^{\infty}|\mathbb E[Y\overline{e_j}]|^2.
$$

## Depends on

- [Past spaces and the backward shift of a weakly stationary process](stationary-past-spaces-and-backward-shift.md)
- [One-step innovations as a wandering subspace](one-step-innovations-as-a-wandering-subspace.md)
- [Orthogonal complement in a Hilbert space](../../../../Analysis/hilbert-spaces/hilbert-projection-theorem/orthogonal-complement.md)
- [Closed subspaces as ranges of orthogonal projections](../../../../Analysis/hilbert-spaces/hilbert-projection-theorem/closed-subspaces-and-ranges-of-orthogonal-projections.md)

## Proof depends on

- [Finite Wold decomposition](../../../../Analysis/operator-theory/bounded-operators/wold-decomposition/exists-wold-decomposition.md) for the backward shift on $M_t$
- [Orthonormal expansion in a finite span](../../../../LinearAlgebra/matrix-decompositions/iterative-methods-for-linear-systems/arnoldi-and-lanczos-iterations/eq-sum-inner-smul-of-mem-span.md)
- [Pythagorean identity for the Wold decomposition](../../../../Analysis/operator-theory/bounded-operators/wold-decomposition/wold-norm-sq.md)
- [Convergence criterion for monotone real sequences](../../../../Analysis/sequences-and-series/limits-of-real-sequences/monotone-convergence.md)
- [Completeness of $L^p$ for $1\le p\le\infty$](../../../../MeasureTheory/lp-spaces/completeness-of-lp-spaces/inst-complete-space.md)
- [Finite blocks of consecutive innovations](finite-blocks-of-consecutive-innovations.md): work inside $M_t$, where $F_n^\perp=M_{t-n}$.
- [The double orthogonal complement is the closure](../../../../Analysis/hilbert-spaces/hilbert-projection-theorem/the-double-orthogonal-complement-is-the-closure.md): the span of all the blocks has orthogonal complement $M_{-\infty}$ inside $M_t$; taking the complement again gives its closure.
- [Projections onto an increasing family of subspaces](../../../../Analysis/hilbert-spaces/hilbert-projection-theorem/projections-onto-an-increasing-family-of-subspaces.md): the projections onto $F_n$ converge in mean square to the projection onto $N_t$.
- [Closed subspaces as ranges of orthogonal projections](../../../../Analysis/hilbert-spaces/hilbert-projection-theorem/closed-subspaces-and-ranges-of-orthogonal-projections.md): project inside the closed Hilbert space $M_t$; the orthogonal residual identifies the same projection in $L^2$.
- [Innovation covariance and constant lag pairings](innovation-covariance-and-constant-lag-pairings.md): dividing by $\sigma$ makes the innovations orthonormal.
- [Positive-definite real or complex inner product](../../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/complex-inner-product-and-its-induced-norm.md): orthogonality removes the projection residual from $\langle e_j,Y\rangle$.
- [Self-pairing as a squared seminorm](../../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/self-pairing-as-a-squared-seminorm.md): evaluate the squared norm of a finite orthogonal sum by pairing it with itself.
- [Normed vector space](../../../../Analysis/banach-spaces/normed-spaces/normed-space.md): the triangle inequality bounds the difference of two norms by the norm of the difference.
- [The Hilbert basis built from a dense orthonormal family retains its vectors](../../../../Analysis/hilbert-spaces/orthogonal-systems-and-general-orthogonal-series/vectors-of-the-basis-from-a-dense-orthonormal-family.md): the Hilbert basis constructed in $N_t$ has vectors $e_j$.
- [Parseval’s identity for a Hilbert basis](../../../../Analysis/hilbert-spaces/orthogonal-systems-and-general-orthogonal-series/parseval-for-a-hilbert-basis.md): apply the identity with both arguments equal to $P_{N_t}Y$ for the squared norm formula.

## Expansion

Formalize the passage from the finite blocks to $N_t$ with orthogonal
complements taken inside $M_t$, and the resulting projection series in $L^2$.

## Sources

- The result is derived here.
