# Submodule union of a nonempty chain

Let $R$ be a commutative ring with identity and $M$ an $R$-module. Let $\mathcal C$
be a nonempty family of submodules of $M$ in which any two members are comparable
by inclusion. Their set union

$$
U=\bigcup_{L\in\mathcal C}L
$$

is an $R$-submodule of $M$. For every $L\in\mathcal C$ and $x\in L$, the annihilator
of $x$ is the same in $L$, $U$, and $M$:

$$
\{r\in R:rx=0\text{ in }L\}
=\{r\in R:rx=0\text{ in }U\}
=\{r\in R:rx=0\text{ in }M\}.
$$

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Module over a semiring](../../../../Algebra/modules/module.md)
- [Submodule](../../../../Algebra/modules/submodule.md)
- [Partially ordered set](../../../../Order/ordered-sets/preorders-partial-orders-and-bounds/partial-order.md), for the inclusion order.

## Proof depends on

- [Underlying set of a directed supremum of submodules](../../../commutative-rings/ideals-and-ideal-operations/products-and-powers-of-ideals/ratliff-rush-closure-and-ideal-powers/directed-union-of-submodules.md)

## Expansion

Separate the submodule structure on the union from the comparison of element
annihilators under the two inclusions $L\subseteq U\subseteq M$.

## Sources

- For the setting of the chain argument, Allen Altman and Steven Kleiman,
  [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf),
  version of 1 September 2013, first paragraph of the proof of Proposition (17.9),
  p. 102 (not read; unverified). The lemma is derived here.
