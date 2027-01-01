# Least solutions of linear equations over complete idempotent semirings

Let $S$ be a [semiring](../../../../modules/module.md) with $0$ and $1$, in which $0a = a0 = 0$ and $a + a = a$ for all $a \in S$. The multiplication need not be commutative, and $1 = 0$ is allowed. Write $a \le b$ if $a + b = b$. This is a partial order on $S$, in which $0$ is the least element and $a + b$ is the least upper bound of $a$ and $b$. Suppose that $S$ with this order is a [complete lattice](../../../../../Order/lattices-boolean-algebras/complete-lattices-and-infinite-joins/complete-lattice.md), and that the multiplication preserves arbitrary suprema:

$$
c \cdot \sup T = \sup \{ ct : t \in T \}, \qquad (\sup T) \cdot c = \sup \{ tc : t \in T \} \qquad \text{for all } c \in S, \ T \subseteq S.
$$

Let $n \ge 1$, let $A$ be an $n \times n$ matrix over $S$, and let $b \in S^n$ be a column vector. Matrices over $S$ are added and multiplied as usual and compared entry by entry. Let $A^0$ be the identity matrix, and let $A^*$ be the matrix whose entries are

$$
(A^*)_{ij} = \sup_{k \ge 0} \, (A^k)_{ij}.
$$

Then $x = A^* b$ satisfies $x = Ax + b$, and $A^* b \le y$ for every $y \in S^n$ with $Ay + b \le y$. In particular $A^* b$ is the least solution of the equation $x = Ax + b$ in $S^n$.

## Expansion

A finite sum in $S$ is the supremum of its terms, and suprema can be taken in any order. So the multiplication of matrices over $S$ also preserves suprema, taken entry by entry, in each of its two factors, and in particular it preserves the order. This gives $A A^* = \sup_{k \ge 1} A^k$, so $A A^* + I = A^*$, where $I$ is the identity matrix, and $A (A^* b) + b = A^* b$. Now let $Ay + b \le y$. Then $b \le y$ and $Ay \le y$. If $A^k b \le y$, then $A^{k+1} b \le Ay \le y$. By induction $A^k b \le y$ for all $k \ge 0$, and so $A^* b = \sup_{k \ge 0} A^k b \le y$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the book of Baccelli, Cohen, Olsder and Quadrat for the least solution of a linear equation in a complete dioid, compare the assumptions and the statement with it and give the place.

## Depends on

- [Module over a semiring](../../../../modules/module.md), for semirings
- [Idempotent semirings as join semilattices](../../../../ordered-algebraic-structures/ordered-rings-and-fields/idempotent-semirings-as-join-semilattices/statement.md)
- [Complete lattice](../../../../../Order/lattices-boolean-algebras/complete-lattices-and-infinite-joins/complete-lattice.md)
- [Quantale multiplication](../../../../ordered-algebraic-structures/ordered-monoids-and-groups/quantale-multiplication/statement.md), for a multiplication that preserves arbitrary suprema
- [Least element of a subset S of a partially ordered set: an element m of S with m ≤ s for every s in S](../../../../../Order/ordered-sets/least-element.md)

## Proof depends on

None.

## Sources

- F. Baccelli, G. Cohen, G. J. Olsder and J.-P. Quadrat, *Synchronization and Linearity: An Algebra for Discrete Event Systems*, Wiley, 1992 (not read; unverified).
- J. S. Golan, *Semirings and their Applications*, Kluwer Academic Publishers, 1999 (not read; unverified).
