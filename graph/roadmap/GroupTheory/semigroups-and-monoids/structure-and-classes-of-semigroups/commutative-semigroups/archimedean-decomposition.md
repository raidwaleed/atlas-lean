# The archimedean decomposition of a commutative semigroup

Let $S$ be a commutative semigroup; the empty semigroup is allowed. A commutative semigroup $T$ is *archimedean* if for all $a, b \in T$ there are an integer $m \ge 1$ and an element $x \in T$ with $a^m = xb$. A *semilattice* is here a commutative semigroup in which $yy = y$ for every element $y$. A congruence on $S$ is an equivalence relation $\rho$ on $S$ such that $a \mathrel\rho b$ and $c \mathrel\rho d$ imply $ac \mathrel\rho bd$.

For $a, b \in S$ write $a \sim b$ if there are integers $m, n \ge 1$ and elements $x, y \in S$ with

$$a^m = xb \qquad \text{and} \qquad b^n = ya.$$

Then $\sim$ is a congruence on $S$, the quotient $S / {\sim}$ is a semilattice, and each class of $\sim$ is a subsemigroup of $S$ that is archimedean. Moreover, $\sim$ is the only congruence on $S$ with these two properties of the quotient and of the classes, and it is contained in every congruence $\rho$ on $S$ for which $S / \rho$ is a semilattice.

## Expansion

If $a^m = xb$ and $b^n = yc$, then $a^{mn} = x^n b^n = (x^n y) c$, which gives the transitivity of $\sim$. In a similar way one sees that $a \sim b$ implies $ac \sim bc$, and $a \sim a^2$ holds because $a^3 = a \cdot a^2$ and $a^2 = a \cdot a$. So $S / {\sim}$ is a semilattice, and a class $A$ is closed under products. If $a, b \in A$ and $a^m = xb$ with $x \in S$, then $a^{m+1} = (ax) b$, and the semilattice laws in the quotient show that $ax \in A$; so $A$ is archimedean. If $S / \rho$ is a semilattice and $a \sim b$, then each of the classes of $a$ and $b$ modulo $\rho$ is a multiple of the other, and so they are equal. If moreover the classes of $\rho$ are archimedean, then $a \mathrel\rho b$ implies $a \sim b$ by definition. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the article of Tamura and Kimura for the decomposition of a commutative semigroup, compare the statement with it and give the place.

## Depends on

- [An associative binary operation on a set](../../monoid-structure-and-transport/semigroups/an-associative-binary-operation-on-a-set.md)
- [Commutative binary operation](../../commutative-binary-operation.md)
- [Multiplication-compatible equivalence relations](../../congruences-and-quotients-of-monoids/multiplication-compatible-equivalence-relations.md)
- [Multiplication-closed subsets](../../submonoids-and-subsemigroups/subsemigroups/multiplication-closed-subsets.md)

## Proof depends on

- [When two elements give the same quotient class](../../congruences-and-quotients-of-monoids/when-two-elements-give-the-same-quotient-class.md)

## Sources

- T. Tamura and N. Kimura, *On decompositions of a commutative semigroup*, *Kōdai Mathematical Seminar Reports* 6 (1954), 109–112 (not read; unverified).
- A. H. Clifford and G. B. Preston, *The Algebraic Theory of Semigroups*, Volume I, Mathematical Surveys 7, American Mathematical Society, 1961 (not read; unverified).
