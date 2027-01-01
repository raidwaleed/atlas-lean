# The Wagner–Preston representation of an inverse semigroup

Let $S$ be an inverse semigroup: a semigroup in which for every $a$ there is exactly one element $a^{-1}$ with $a a^{-1} a = a$ and $a^{-1} a a^{-1} = a^{-1}$. The empty semigroup is allowed.

A *partial bijection* of the set $S$ is a bijection $\alpha \colon D \to E$ between two subsets $D$ and $E$ of $S$, which may be empty; $D$ is its domain. The composite $\alpha \beta$ of two partial bijections is the map $x \mapsto \alpha(\beta(x))$ whose domain is the set of all $x$ in the domain of $\beta$ for which $\beta(x)$ lies in the domain of $\alpha$. It is again a partial bijection, and with this operation the partial bijections of $S$ form a semigroup $\mathcal I(S)$.

For $a \in S$ put $D_a = \{ x \in S : a^{-1} a x = x \}$. Then the map

$$\lambda_a \colon D_a \to D_{a^{-1}}, \qquad \lambda_a(x) = ax,$$

is a bijection with inverse map $\lambda_{a^{-1}}$, and the map $S \to \mathcal I(S)$, $a \mapsto \lambda_a$, is injective and satisfies $\lambda_{ab} = \lambda_a \lambda_b$ for all $a, b \in S$.

## Expansion

If $x \in D_a$, then $a a^{-1}(ax) = ax$ and $a^{-1}(ax) = x$, and the same holds with $a^{-1}$ in place of $a$. This gives the bijection. Since idempotents of $S$ commute, $(ab)^{-1} = b^{-1} a^{-1}$. An element $x$ lies in the domain of $\lambda_a \lambda_b$ if and only if $b^{-1} b x = x$ and $a^{-1} a b x = bx$, and one checks with the commuting idempotents $a^{-1} a$ and $b b^{-1}$ that this holds if and only if $b^{-1} a^{-1} a b x = x$. Hence $\lambda_{ab} = \lambda_a \lambda_b$. If $\lambda_a = \lambda_b$, then $D_a = D_b$ contains $a^{-1} a$ and $b^{-1} b$. This gives $b^{-1} b a^{-1} a = a^{-1} a$ and $a^{-1} a b^{-1} b = b^{-1} b$, so $a^{-1} a = b^{-1} b$, and the value of $\lambda_a = \lambda_b$ at this element is both $a$ and $b$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Howie's book for the Wagner–Preston theorem, compare the statement and the side on which the maps are written with it and give the place.

## Depends on

- [An associative binary operation on a set](../../monoid-structure-and-transport/semigroups/an-associative-binary-operation-on-a-set.md)
- [Mutual Inverse](../../decision-problems-in-semigroups/mutual-inverse.md)
- [Multiplication-preserving maps and group homomorphisms](../../group-homomorphism.md)

## Proof depends on

- [Regular semigroups with commuting idempotents](regular-semigroups-with-commuting-idempotents.md)

## Related topics

- [Definition of partial bijections](../../../../SetTheory/sets-functions-relations/partial-bijections/definition-of-partial-bijections.md), in a form in which the maps also have values outside of their domains
- [Cayley's theorem: every group embeds in the symmetric group on itself](../../../permutation-groups/group-actions/cayley-theorem.md)

## Sources

- G. B. Preston, *Representations of inverse semi-groups*, *Journal of the London Mathematical Society* 29 (1954), 411–419 (not read; unverified).
- J. M. Howie, *Fundamentals of Semigroup Theory*, London Mathematical Society Monographs, New Series 12, Oxford University Press, 1995 (not read; unverified).
