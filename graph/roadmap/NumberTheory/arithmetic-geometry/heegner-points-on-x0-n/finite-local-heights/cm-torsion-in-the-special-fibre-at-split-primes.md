# Torsion of a CM elliptic curve in the special fibre at a split prime

Let $K$, $\mathcal O_K$, $L$, $E$, $\iota$, $v$, $p$, $\overline k$ and $\widetilde E$ be as in
[Ordinary reduction of a CM elliptic curve at a split prime](ordinary-reduction-of-cm-curves-at-split-primes.md), with $p$ split in $K$, and
write $p\mathcal O_K=\mathfrak q\overline{\mathfrak q}$, where $\mathfrak q$ is the prime of $K$ below $v$. Let $\mathcal E$ be the
[Néron model](../../../../AlgebraicGeometry/abelian-varieties/neron-model.md) of $E$ over the completion $\mathcal O_v$ of the valuation ring
of $v$, an elliptic curve over $\mathcal O_v$. For an ideal $\mathfrak a\ne0$ of $\mathcal O_K$ let $E[\mathfrak a]$ be the subgroup scheme of
$E$ over the completion $L_v$ killed by $\iota(\alpha)$ for all $\alpha\in\mathfrak a$, and $\mathcal E[\mathfrak a]$ its scheme-theoretic
closure in $\mathcal E$, a finite flat subgroup scheme over $\mathcal O_v$.

**Theorem.** For every $n\ge1$, over $\overline k$:

1. the special fibre of $\mathcal E[\mathfrak q^n]$ is the connected component of $\widetilde E[p^n]$ and is isomorphic to the group scheme
   $\mu_{p^n}$ of $p^n$-th roots of unity;
2. the special fibre of $\mathcal E[\overline{\mathfrak q}^{\,n}]$ is étale and isomorphic to the constant group $\mathbb Z/p^n\mathbb Z$; its
   points are the reductions of the points of $E[\overline{\mathfrak q}^{\,n}]$, and they are all the points of $\widetilde E[p^n](\overline k)$.

In terms of points: every point of $E(\overline L)$ killed by $\mathfrak q^n$ reduces to the origin at every place above $v$, and reduction maps
the points killed by $\overline{\mathfrak q}^{\,n}$ bijectively onto $\widetilde E[p^n](\overline k)$.

## Depends on

- [Ordinary reduction of a CM elliptic curve at a split prime](ordinary-reduction-of-cm-curves-at-split-primes.md), for the setting
- [Néron model of an abelian variety](../../../../AlgebraicGeometry/abelian-varieties/neron-model.md)
- [Decomposition of rational primes in a quadratic field](../../../algebraic-number-theory/quadratic-fields/ideals-and-orders-in-quadratic-fields/quadratic-field-prime-decomposition.md)

## Proof depends on

- [Ordinary reduction of a CM elliptic curve at a split prime](ordinary-reduction-of-cm-curves-at-split-primes.md), for the injectivity of
  reduction on $E[\overline{\mathfrak q}^{\,n}]$
- [Formal group of a Weierstrass curve](../../../../AlgebraicGeometry/elliptic-curves/reduction-and-integral-models/formal-group/formal-group.md)

## Expansion

A good expansion gives pages to the scheme-theoretic closure of a finite subgroup scheme of the generic fibre of a finite flat group scheme over
a discrete valuation ring, and to the structure $\mu_{p^n}\times\mathbb Z/p^n\mathbb Z$ of the $p^n$-torsion of an ordinary elliptic curve over an
algebraically closed field of characteristic $p$, both with sources.

## Sources

- The statement in this form and its proof are derived here. B. H. Gross and D. B. Zagier, *Heegner points and derivatives of $L$-series*,
  Invent. Math. 84 (1986), 225–320, III §3, p. 256, use the étale kernel and the multiplicative part of order $p^e$ in the reduction of Heegner
  points at primes dividing the level (not read; unverified).
