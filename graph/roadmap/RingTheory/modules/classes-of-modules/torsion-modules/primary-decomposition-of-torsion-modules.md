# Primary decomposition of torsion modules over a Dedekind domain

Let $A$ be a Dedekind domain. Here a field counts as a Dedekind domain. Let $M$ be a [torsion module](../../../../Algebra/modules/torsion-submodule.md) over $A$: for every $x \in M$ there is an element $a \in A$ with $a \ne 0$ and $ax = 0$. No finiteness of $M$ is assumed. For a nonzero prime ideal $P$ of $A$ let

$$M(P) = \{ x \in M : P^n x = 0 \text{ for some integer } n \ge 0 \}.$$

Then each $M(P)$ is a submodule of $M$, and $M$ is the direct sum of the submodules $M(P)$, where $P$ runs over all nonzero prime ideals of $A$:

$$M = \bigoplus_{P} M(P).$$

If $A$ is a field, then there is no such $P$, and $M = 0$.

## Expansion

Let $x \in M$ with $x \ne 0$, and let $I$ be the ideal of the elements $a \in A$ with $ax = 0$. It is a nonzero proper ideal, so it is a product of powers $P_1^{n_1}, \dots, P_r^{n_r}$ of different nonzero prime ideals with $r \ge 1$ and $n_i \ge 1$. By the Chinese remainder theorem the module $Ax \cong A/I$ is the direct sum of modules isomorphic to $A/P_i^{n_i}$. So $x$ is a sum of elements of the submodules $M(P_i)$. To see that the sum of all submodules $M(P)$ is direct, let $x_1 + \dots + x_r = 0$ with $x_i \in M(P_i)$ for different prime ideals $P_i$. Then $x_1$ is annihilated by a power of $P_1$ and by a product of powers of $P_2, \dots, P_r$. The sum of these two ideals is $A$, so $x_1 = 0$, and in the same way all $x_i$ are $0$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Kaplansky's article for the primary decomposition of torsion modules over a Dedekind ring, compare the statement with it, in particular whether a field is allowed, and give the place.

## Depends on

- [Torsion submodule](../../../../Algebra/modules/torsion-submodule.md)
- [Submodule](../../../../Algebra/modules/submodule.md)

## Proof depends on

- [Unique factorisation of ideals in a Dedekind domain](../../../dedekind-domains/ideal-unique-factorization.md)
- [First isomorphism theorem for modules](../../../../Algebra/modules/first-isomorphism-theorem-modules.md)
- [Chinese remainder theorem for pairwise comaximal ideals](../../../commutative-rings/ideals-and-ideal-operations/operations-on-ideals/chinese-remainder-theorem-for-rings.md)
- [Powers of comaximal ideals are comaximal](../../../commutative-rings/ideals-and-ideal-operations/operations-on-ideals/powers-of-comaximal-ideals-are-comaximal.md)

## Related topics

- [Modules over a Dedekind domain that are annihilated by a nonzero element](modules-annihilated-by-a-nonzero-element.md)

## Sources

- Irving Kaplansky, *Modules over Dedekind rings and valuation rings*, Transactions of the American Mathematical Society 72 (1952), 327–340 (not read; unverified).
