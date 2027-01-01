# The minimum group congruence of an inverse semigroup

Let $S$ be a nonempty inverse semigroup: a nonempty semigroup in which for every $a$ there is exactly one element $a^{-1}$ with $a a^{-1} a = a$ and $a^{-1} a a^{-1} = a^{-1}$. For $s, t \in S$ write $s \mathrel\sigma t$ if there is an element $e \in S$ with $ee = e$ and $es = et$.

Then $\sigma$ is a congruence on $S$, that is, an equivalence relation for which $s \mathrel\sigma t$ and $u \mathrel\sigma v$ imply $su \mathrel\sigma tv$, and the quotient semigroup $S / \sigma$ is a group. Moreover, $\sigma$ is contained in every congruence $\rho$ on $S$ for which $S / \rho$ is a group.

## Expansion

The idempotents of $S$ commute, and a product of two of them is idempotent. If $es = et$ and $ft = fu$ with idempotents $e$ and $f$, then $(ef)s = f(es) = f(et) = e(ft) = e(fu) = (ef)u$, so $\sigma$ is transitive. If $es = et$ and $c \in S$, then $c e c^{-1}$ is idempotent and $(c e c^{-1}) c = ce$, which gives $(c e c^{-1}) cs = (c e c^{-1}) ct$, and clearly $e(sc) = e(tc)$. So $\sigma$ is a congruence. Any two idempotents $e$ and $f$ are related, because $(ef)e = ef = (ef)f$, and $es \mathrel\sigma s$ for every $s \in S$. For each $s$ the class of the idempotents is represented by both $s s^{-1}$ and $s^{-1} s$, so it is a two-sided identity of $S / \sigma$, and the class of $s^{-1}$ is a two-sided inverse of the class of $s$. If $S / \rho$ is a group, then every idempotent of $S$ has the identity as its class, and $es = et$ implies $s \mathrel\rho t$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Howie's book for the minimum group congruence on an inverse semigroup, compare the statement with it and give the place.

## Depends on

- [An associative binary operation on a set](../../monoid-structure-and-transport/semigroups/an-associative-binary-operation-on-a-set.md)
- [Mutual Inverse](../../decision-problems-in-semigroups/mutual-inverse.md)
- [Multiplication-compatible equivalence relations](../../congruences-and-quotients-of-monoids/multiplication-compatible-equivalence-relations.md)
- [Group](../../../group-basics/group.md)

## Proof depends on

- [Regular semigroups with commuting idempotents](regular-semigroups-with-commuting-idempotents.md)
- [A product of commuting idempotents](../../powers-torsion-and-roots-of-unity/products-of-commuting-idempotents-are-idempotent/a-product-of-commuting-idempotents.md)
- [When two elements give the same quotient class](../../congruences-and-quotients-of-monoids/when-two-elements-give-the-same-quotient-class.md)

## Sources

- J. M. Howie, *Fundamentals of Semigroup Theory*, London Mathematical Society Monographs, New Series 12, Oxford University Press, 1995 (not read; unverified).
- M. V. Lawson, *Inverse Semigroups: The Theory of Partial Symmetries*, World Scientific, 1998 (not read; unverified).
