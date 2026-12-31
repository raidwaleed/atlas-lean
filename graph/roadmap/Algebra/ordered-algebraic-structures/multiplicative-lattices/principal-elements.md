# Principal elements of a multiplicative lattice

A multiplicative lattice is a [complete lattice](../../../Order/lattices-boolean-algebras/complete-lattices-and-infinite-joins/complete-lattice.md) $L$ with a commutative and associative multiplication such that $A \bigl( \bigvee_i B_i \bigr) = \bigvee_i A B_i$ for all $A \in L$ and all families $(B_i)$ in $L$, and such that the greatest element $I$ of $L$ satisfies $A I = A$ for all $A \in L$. For $A, B \in L$ let $A : B$ be the join of all $X \in L$ with $XB \le A$. An element $E \in L$ is called principal if, for all $A, B \in L$,

$$A \wedge BE = \bigl( (A : E) \wedge B \bigr) E \qquad \text{and} \qquad (A \vee BE) : E = (A : E) \vee B.$$

In every multiplicative lattice the greatest element $I$ is principal, and the product of two principal elements is principal.

## Expansion

Because multiplication distributes over joins, $XB \le A$ holds if and only if $X \le A : B$, and from this $(A : F) : E = A : EF$ follows. Let $E$ and $F$ be principal. The first identity for $F$, applied to $A$ and $BE$, and then the first identity for $E$, applied to $A : F$ and $B$, give $A \wedge BEF = \bigl( (A : EF) \wedge B \bigr) EF$. In the same way the second identity for $F$ and then the one for $E$ give $(A \vee BEF) : EF = (A : EF) \vee B$. For $I$ both identities hold because $A : I = A$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Dilworth's article for the definition of a principal element and for the product of principal elements, compare the statement with it and give the place.

## Depends on

- [Complete lattice](../../../Order/lattices-boolean-algebras/complete-lattices-and-infinite-joins/complete-lattice.md)

## Proof depends on

None.

## Sources

- R. P. Dilworth, Abstract commutative ideal theory, *Pacific Journal of Mathematics* 12 (1962), 481–498 (not read; unverified).
