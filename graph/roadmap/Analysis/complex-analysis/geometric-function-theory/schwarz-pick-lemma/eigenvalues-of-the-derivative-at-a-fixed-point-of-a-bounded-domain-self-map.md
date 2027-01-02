# Eigenvalues at a fixed point of a holomorphic self-map of a bounded open set

Let $U$ be a bounded open subset of $\mathbb C^n$, let $a\in U$, and let $f:U\to U$ be holomorphic with $f(a)=a$. Every eigenvalue $\lambda$ of the complex derivative $Df(a)$ satisfies $|\lambda|\le 1$.

## Proof sketch

The proof uses:

- [Chain rule for Jacobian matrices](../../../real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix-comp.md): write $f^{\circ j}$ for the $j$-fold composition. Every iterate is holomorphic, takes values in $U$, and fixes $a$. Applying the chain rule to its underlying real maps, whose derivatives here are complex linear, gives $D(f^{\circ j})(a)=Df(a)^j$.
- [Cauchy estimate for the first derivative on a ball](../../several-complex-variables/holomorphic-functions-of-several-variables-are-a/norm-fderiv-le-of-forall-mem-closed-ball.md): choose $r>0$ with $\overline B(a,r)\subset U$ and $M$ with $\|z\|\le M$ throughout $U$. Every iterate on this same ball is bounded by $M$, so $\|D(f^{\circ j})(a)\|\le M/r$ for every $j\ge1$. For a unit eigenvector $v$, this bounds $\|Df(a)^jv\|=|\lambda|^j$ independently of $j$. A modulus greater than one would make these powers unbounded.

## Remarks

[Schwarz–Pick lemma, derivative form](norm-deriv-div-one-sub-sq-le-of-maps-to.md): the derivative form of Schwarz–Pick at a fixed point of the unit disc gives the one-variable disc case. Here the set is any bounded open subset of complex coordinate space, and the conclusion is only about eigenvalues at a fixed point.

The statement uses:

- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): the derivative is the complex-linear map at the specified point, represented in coordinates by the holomorphic Jacobian.
- [Eigenvalues of a linear map](../../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/eigenvalues.md): $\lambda$ is an eigenvalue if $Df(a)v=\lambda v$ for some nonzero complex vector $v$.
- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md): openness provides a ball about the fixed point inside $U$; boundedness means a ball of finite radius contains all of $U$.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf#page=40), v4.5 (December 9, 2026), §1.5: the eigenvalue bound is posed as an exercise in Exercise 1.5.6, printed p. 40.
