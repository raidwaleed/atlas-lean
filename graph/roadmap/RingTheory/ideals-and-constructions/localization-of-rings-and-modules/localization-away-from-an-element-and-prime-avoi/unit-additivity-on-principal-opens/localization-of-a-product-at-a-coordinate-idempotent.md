# Localization of a product at a coordinate idempotent

Let $t\ge 1$ be an integer, let $B_1,\ldots,B_t$ be commutative rings with identity,
and put $B=\prod_{j=1}^t B_j$ with coordinatewise operations. For $1\le i\le t$,
let $e_i$ be the idempotent with entry $1$ in position $i$ and $0$ elsewhere.

Write $B_{e_i}$ for the localization at the powers of $e_i$. Projection to coordinate
$i$ induces a ring isomorphism

$$
B_{e_i}\longrightarrow B_i,\qquad
\frac{(b_1,\ldots,b_t)}{e_i^n}\longmapsto b_i
\quad (b_j\in B_j,\ n\in\mathbb N_0).
$$

The factors may include the zero ring.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Finite products of commutative rings](../../../../commutative-rings/minimal-primes-and-total-fractions/finite-products-of-rings.md)
- [Idempotent element for a multiplication](../../../products-of-rings-and-fields/idempotents-and-decompositions/idempotent-element.md)
- [Fractions with power denominators](../../../../../GroupTheory/semigroups-and-monoids/monoid-localization-and-group-completion/localization-at-powers-of-one-element/fractions-with-power-denominators.md)

## Proof depends on

- [Presenting a principal localization by adjoining one inverse](../polynomial-models-for-localization/one-variable-presentation.md)
- [Unit: an element with a two-sided inverse](../../../../../GroupTheory/semigroups-and-monoids/ring-unit.md)

## Expansion

The projection must extend to the localization. The inverse must preserve the identity
in the localized ring, even though inserting a single coordinate need not preserve the
identity in the product.

## Sources

- For the product decomposition setting, Neil Epstein, *Fundamental algebraic sets and
  locally unit-additive rings*, *Journal of Pure and Applied Algebra* **229** (2025),
  no. 11, article 108112; [arXiv:2502.20544v2](https://arxiv.org/abs/2502.20544v2),
  proof of Theorem 3.6, (1) ⇒ (2), p. 8 (not read; unverified). The lemma is derived here.
