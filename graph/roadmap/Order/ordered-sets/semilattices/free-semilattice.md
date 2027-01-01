# The free semilattice on a set

A *semilattice* is here a commutative semigroup $S$ with $ss = s$ for all $s \in S$; the empty semigroup is allowed.

Let $X$ be a set, which may be empty, and let $F(X)$ be the set of all finite nonempty subsets of $X$ with the operation $(A, B) \mapsto A \cup B$. Then $F(X)$ is a semilattice. For every semilattice $S$ and every map $f \colon X \to S$ there is exactly one map $g \colon F(X) \to S$ with

$$g(A \cup B) = g(A) g(B) \ \text{ for all } A, B \in F(X) \qquad \text{and} \qquad g(\{x\}) = f(x) \ \text{ for all } x \in X.$$

## Expansion

A finite nonempty subset $\{x_1, \dots, x_n\}$, where the $x_i$ are different and $n \ge 1$, is the union of the sets $\{x_i\}$. So the two conditions on $g$ force $g(\{x_1, \dots, x_n\}) = f(x_1) \cdots f(x_n)$. This product does not depend on the order of the elements, because $S$ is commutative. For $g(A \cup B) = g(A) g(B)$ note that in the product $g(A) g(B)$ each factor $f(x)$ with $x \in A \cap B$ occurs twice, and that $f(x) f(x) = f(x)$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Howie's book for the free semilattice on a set, compare the statement with it, in particular whether the empty set is allowed, and give the place.

## Depends on

- [An associative binary operation on a set](../../../GroupTheory/semigroups-and-monoids/monoid-structure-and-transport/semigroups/an-associative-binary-operation-on-a-set.md), for semigroups
- [Commutative binary operation](../../../GroupTheory/semigroups-and-monoids/commutative-binary-operation.md), for semilattices
- [Multiplication-preserving maps and group homomorphisms](../../../GroupTheory/semigroups-and-monoids/group-homomorphism.md), for the first condition on $g$

## Proof depends on

None.

## Sources

- J. M. Howie, *Fundamentals of Semigroup Theory*, London Mathematical Society Monographs, New Series 12, Oxford University Press, 1995 (not read; unverified).
