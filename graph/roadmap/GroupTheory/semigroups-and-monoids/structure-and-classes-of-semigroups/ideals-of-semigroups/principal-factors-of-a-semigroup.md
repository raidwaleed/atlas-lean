# Principal factors of a semigroup

An *ideal* of a semigroup $T$ is here a nonempty subset $I \subseteq T$ with $xy \in I$ and $yx \in I$ for all $x \in I$ and $y \in T$. The *Rees quotient* $T / I$ is the quotient of $T$ by the congruence in which two elements are related if they are equal or both lie in $I$. The class $I$ is the zero of $T / I$, and the other classes have one element each. A semigroup is *simple* if it is not empty and is its only ideal. A semigroup $P$ with zero $0$ is *null* if $xy = 0$ for all $x, y \in P$, and it is *0-simple* if it is not null and $\{0\}$ and $P$ are its only ideals.

Let $S$ be a semigroup and $a \in S$. For $b \in S$ let $J(b)$ be the least ideal of $S$ that contains $b$; it consists of $b$ and of all products $xb$, $by$ and $xby$ with $x, y \in S$. Put $I(a) = \{ b \in J(a) : J(b) \ne J(a) \}$. The *principal factor* of $S$ at $a$ is the semigroup $J(a)$ if $I(a)$ is empty, and the Rees quotient $J(a) / I(a)$ otherwise; in the second case $I(a)$ is an ideal of $S$.

Exactly one of the following holds:

1. $I(a)$ is empty, $J(a)$ is contained in every ideal of $S$, and the semigroup $J(a)$ is simple;
2. $I(a)$ is not empty, and the semigroup $J(a) / I(a)$ has an element different from its zero and is either null or 0-simple.

## Expansion

Write $J = J(a)$. If $I(a)$ is empty, then an ideal $B$ of $S$ contains $ba \in J$ for each $b \in B$, and so it contains $J(ba) = J$. For an ideal $B$ of the semigroup $J$ and $b \in B$, the set $JbJ$ is an ideal of $S$ inside $B$, so it contains $J$. Now let $I = I(a)$ be nonempty, and suppose that $J / I$ is not null. Then there are $x, y \in J$ with $xy \notin I$. The set $JJ$ of all products of two elements of $J$ is an ideal of $S$ inside $J$ and contains $xy$, and $J(xy) = J$, so $JJ = J$ and $JJJ = J$. An ideal of $J / I$ other than the zero ideal comes from an ideal $B$ of the semigroup $J$ that contains $I$ and an element $b \notin I$. Since $J(b) = J$, each element of $J = JJJ$ is a product $uvw$ with $u, v, w \in J$ and $v \in J(b)$, and it follows that it lies in $JbJ \subseteq B$. So $B = J$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the first volume of Clifford and Preston for the principal factors of a semigroup, compare the statement with it and give the place.

## Depends on

- [An associative binary operation on a set](../../monoid-structure-and-transport/semigroups/an-associative-binary-operation-on-a-set.md)
- [Multiplication-compatible equivalence relations](../../congruences-and-quotients-of-monoids/multiplication-compatible-equivalence-relations.md)
- [Nilpotent and 0-simple semigroups, divisibility and eventual embeddings](../../algorithmic-problems-for-finite-semigroups/nilpotent-and-0-simple-finite-semigroups.md), for 0-simple semigroups

## Proof depends on

None.

## Related topics

- [Green's relation $\mathcal{J}$](../../../../TheoryOfComputation/automata-and-formal-languages/automaton-minimization-and-algebraic-theory/green-s-relations/greens-j.md)
- [A finite quotient preserving all divisors of a nonzero element](../../algorithmic-problems-for-finite-semigroups/finite-quotient-from-finite-divisors.md)

## Sources

- A. H. Clifford and G. B. Preston, *The Algebraic Theory of Semigroups*, Volume I, Mathematical Surveys 7, American Mathematical Society, 1961 (not read; unverified).
- J. M. Howie, *Fundamentals of Semigroup Theory*, London Mathematical Society Monographs, New Series 12, Oxford University Press, 1995 (not read; unverified).
