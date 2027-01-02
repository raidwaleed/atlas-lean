# Ordinary reduction of a CM elliptic curve at a split prime

Let $K$ be an imaginary quadratic field with ring of integers $\mathcal O_K$, let $L$ be a number field containing $K$, and let $E$ be an
elliptic curve over $L$ with [complex multiplication](../../../../AlgebraicGeometry/elliptic-curves/isogenies-and-endomorphisms/endomorphism-rings-and-complex-multiplication/elliptic-curve-with-complex-multiplication.md)
by $\mathcal O_K$ defined over $L$: there is an injective ring homomorphism $\iota\colon\mathcal O_K\to\operatorname{End}_L(E)$, normalized by
$\iota(\alpha)^*\omega=\alpha\,\omega$ for every $\alpha\in\mathcal O_K$ and every
[invariant differential](../../../../AlgebraicGeometry/elliptic-curves/faltings-height-of-elliptic-curves/invariant-differential-of-a-weierstrass-equation.md)
$\omega$ of $E$. Let $v$ be a finite place of $L$ at which $E$ has good reduction, that is, whose
[Néron model](../../../../AlgebraicGeometry/abelian-varieties/neron-model.md) over the valuation ring of $v$ is proper, let $p$ be the
characteristic of the residue field of $v$, and let $\widetilde E$ be the reduction of $E$ at $v$ over an algebraic closure $\overline k$ of
that residue field.

**Theorem.** If $p$ [splits](../../../algebraic-number-theory/quadratic-fields/ideals-and-orders-in-quadratic-fields/quadratic-field-prime-decomposition.md)
in $K$, then $\widetilde E$ is ordinary, that is, not
[supersingular](../../../../AlgebraicGeometry/elliptic-curves/elliptic-curves-over-finite-fields/supersingular-elliptic-curves/is-supersingular.md):
$\widetilde E(\overline k)$ has a point of order $p$.

More precisely, write $p\mathcal O_K=\mathfrak q\overline{\mathfrak q}$, where $\mathfrak q$ is the prime of $K$ below $v$, and fix a place of
$\overline L$ above $v$ for reducing points. For every $n\ge1$, reduction is injective on the group $E[\overline{\mathfrak q}^{\,n}]$ of points of
$E(\overline L)$ killed by $\iota(\alpha)$ for all $\alpha\in\overline{\mathfrak q}^{\,n}$, a cyclic group of order $p^n$.

## Depends on

- [Elliptic curve with complex multiplication](../../../../AlgebraicGeometry/elliptic-curves/isogenies-and-endomorphisms/endomorphism-rings-and-complex-multiplication/elliptic-curve-with-complex-multiplication.md)
- [Invariant differential of a Weierstrass equation](../../../../AlgebraicGeometry/elliptic-curves/faltings-height-of-elliptic-curves/invariant-differential-of-a-weierstrass-equation.md), for the normalization
- [Néron model of an abelian variety](../../../../AlgebraicGeometry/abelian-varieties/neron-model.md), for good reduction and the reduction
- [Decomposition of rational primes in a quadratic field](../../../algebraic-number-theory/quadratic-fields/ideals-and-orders-in-quadratic-fields/quadratic-field-prime-decomposition.md)
- [Supersingular elliptic curves](../../../../AlgebraicGeometry/elliptic-curves/elliptic-curves-over-finite-fields/supersingular-elliptic-curves/is-supersingular.md)

## Proof depends on

- [Formal group of a Weierstrass curve](../../../../AlgebraicGeometry/elliptic-curves/reduction-and-integral-models/formal-group/formal-group.md), for the points that reduce to the origin and the action of $\iota(\alpha)$ on them

## Expansion

A good expansion separates the structure $E[\mathfrak a]\cong\mathcal O_K/\mathfrak a$ of the torsion of a curve with complex multiplication by
$\mathcal O_K$ from the action of the endomorphisms on the formal group, and adds the converse, supersingular reduction when $p$ does not split,
with a source.

## Sources

- The statement in this form and its proof are derived here. It is the direction of Deuring's criterion used by B. H. Gross and D. B.
  Zagier, *Heegner points and derivatives of $L$-series*, Invent. Math. 84 (1986), 225–320, III §3, p. 256 (not read; unverified).
