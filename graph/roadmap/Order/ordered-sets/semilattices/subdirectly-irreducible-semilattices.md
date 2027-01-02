# Subdirectly irreducible semilattices

Let $S$ be a nonempty *semilattice*, that is, a commutative semigroup with $ss = s$ for all $s \in S$. A congruence on $S$ is an equivalence relation that is compatible with the multiplication. The semilattice $S$ is subdirectly irreducible if among its congruences other than the identity relation there is a least one; so a semilattice with one element is not subdirectly irreducible.

Then $S$ is subdirectly irreducible if and only if it has exactly two elements. Any two semilattices with two elements are isomorphic.

## Expansion

If $S$ has two elements, then its only congruence other than the identity relation is $S \times S$. Conversely, write $x \ge a$ if $xa = a$. Then $xy \ge a$ holds if and only if $x \ge a$ and $y \ge a$. So for each $a \in S$ the relation $\theta_a$ that holds between $x$ and $y$ if both or none of $x \ge a$ and $y \ge a$ are true is a congruence with at most two classes. Let $S$ be subdirectly irreducible and let $\mu$ be its least congruence other than the identity relation. Choose $(x, y) \in \mu$ with $x \ne y$. Since $x \ge y$ and $y \ge x$ cannot both hold, $(x, y)$ is not in $\theta_x$ or not in $\theta_y$. This congruence does not contain $\mu$, so it is the identity relation, and $S$ has at most two elements. It does not have only one. In a semilattice $\{x, y\}$ with $x \ne y$ the product $xy$ is $x$ or $y$, and the multiplication table is determined by this choice. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the book of Burris and Sankappanavar for the subdirectly irreducible semilattices, compare the statement with it, in particular whether an algebra with one element counts as subdirectly irreducible, and give the place.

## Depends on

- [Subdirectly irreducible algebras](../../../Algebra/algebraic-identities/undecidable-properties-of-finite-algebras/subdirectly-irreducible-algebras.md), for the definition, with the multiplication as the only operation
- [Congruences of an algebra](../../../Algebra/algebraic-identities/undecidable-properties-of-finite-algebras/congruences-of-an-algebra.md), for congruences
- [Commutative binary operation](../../../GroupTheory/semigroups-and-monoids/commutative-binary-operation.md), for semilattices
- [An associative binary operation on a set](../../../GroupTheory/semigroups-and-monoids/monoid-structure-and-transport/semigroups/an-associative-binary-operation-on-a-set.md), for semigroups

## Proof depends on

None.

## Related topics

- [Birkhoff’s subdirect representation theorem](../../../Algebra/algebraic-identities/undecidable-properties-of-finite-algebras/birkhoff-subdirect-representation-theorem.md)

## Sources

- S. Burris and H. P. Sankappanavar, *A Course in Universal Algebra*, Graduate Texts in Mathematics 78, Springer, 1981, [doi:10.1007/978-1-4613-8130-3](https://doi.org/10.1007/978-1-4613-8130-3) (not read; unverified).
