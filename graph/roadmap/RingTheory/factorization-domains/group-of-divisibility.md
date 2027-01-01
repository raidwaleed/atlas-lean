# The group of divisibility of a domain

Let $D$ be an [integral domain](../../Algebra/rings-and-fields/domain.md) with [field of fractions](../../Algebra/rings-and-fields/integral-domains-and-fields-of-fractions/fraction-classes-form-a-field.md) $K$, let $K^* = K \setminus \{0\}$, and let $D^*$ be the group of units of $D$. The group of divisibility of $D$ is the abelian group $G(D) = K^* / D^*$ with the relation

$$x D^* \le y D^* \quad \text{if and only if} \quad \frac{y}{x} \in D.$$

This relation is well defined, it is a [partial order](../../Order/ordered-sets/preorders-partial-orders-and-bounds/partial-order.md) on $G(D)$, and $\alpha \le \beta$ implies $\alpha \gamma \le \beta \gamma$ for all $\alpha, \beta, \gamma \in G(D)$.

A greatest common divisor of $a, b \in D$ is a common divisor of $a$ and $b$ in $D$ that is divisible by every common divisor of $a$ and $b$ in $D$. The ordered set $G(D)$ is a [lattice](../../Order/lattices-boolean-algebras/lattice-order.md) if and only if any two elements of $D$ have a greatest common divisor. In this case, if $d$ is a greatest common divisor of two nonzero elements $a, b \in D$, then $d D^*$ is the meet of $a D^*$ and $b D^*$ in $G(D)$.

## Expansion

If $x$ and $y$ are changed by units of $D$, then $y / x$ is multiplied by a unit of $D$. If $y / x$ and $x / y$ lie in $D$, then they are units, and this gives antisymmetry. Suppose that any two elements of $D$ have a greatest common divisor. If $d$ is a greatest common divisor of nonzero $a, b \in D$, and $c \in D$ is nonzero, then $cd$ is a greatest common divisor of $ca$ and $cb$. Let $u, v \in D$ be nonzero and let the class of $u / v$ be a lower bound of the classes of $a$ and $b$. Then $u$ divides $va$ and $vb$, so it divides $vd$, and the class of $u / v$ is at most that of $d$. So $d D^*$ is the meet of $a D^*$ and $b D^*$. After multiplication by a common denominator this gives all meets in $G(D)$, and inversion turns meets into joins. Conversely, let $G(D)$ be a lattice and $a, b \in D$ be nonzero. The meet of their classes is at least the class of $1$, so it is the class of an element of $D$, and this element is a greatest common divisor. If one of $a, b$ is zero, the other one is a greatest common divisor. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Gilmer's book for the group of divisibility and for its order when the domain is a greatest common divisor domain, compare the statement with it and give the place.

## Depends on

- [Domain: a nontrivial ring in which nonzero elements can be cancelled](../../Algebra/rings-and-fields/domain.md)
- [Fraction classes of an integral domain form a field](../../Algebra/rings-and-fields/integral-domains-and-fields-of-fractions/fraction-classes-form-a-field.md)
- [Unit: an element with a two-sided inverse](../../GroupTheory/semigroups-and-monoids/ring-unit.md)
- [Quotient group by a normal subgroup](../../GroupTheory/group-basics/quotient-group.md)
- [Partially ordered set](../../Order/ordered-sets/preorders-partial-orders-and-bounds/partial-order.md)
- [Lattice: an ordered set in which every two elements have a join and a meet](../../Order/lattices-boolean-algebras/lattice-order.md)

## Proof depends on

None.

## Related topics

- [Valuation domain: divisibility is total](../valuation-rings/valuation-domain-divisibility.md)

## Sources

- R. Gilmer, *Multiplicative Ideal Theory*, Marcel Dekker, 1972 (not read; unverified).
- L. Fuchs and L. Salce, *Modules over Non-Noetherian Domains*, Mathematical Surveys and Monographs 84, American Mathematical Society, 2001 (not read; unverified).
