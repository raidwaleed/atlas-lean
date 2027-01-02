# Integer solvability of a linear system and its congruences

Let $m, n \ge 1$ be integers, let $A$ be an $m \times n$ matrix with integer entries and let $b \in \mathbb{Z}^m$. The following are equivalent:

1. there is an $x \in \mathbb{Z}^n$ with $Ax = b$;
2. for every integer $N \ge 1$ there is an $x \in \mathbb{Z}^n$ such that every entry of $Ax - b$ is divisible by $N$.

## Expansion

An integer solution gives a solution modulo every positive integer. Conversely, suppose that the second condition holds. Let $P$ and $Q$ be integer matrices with determinant $\pm 1$ such that $D = PAQ$ has positive entries $d_1, \dots, d_r$ in the first $r$ places of the diagonal and zeros elsewhere, and let $c = Pb$. Then $Ax = b$ has an integer solution exactly if $Dy = c$ has one, and the same holds for the congruences modulo $N$. Choose an integer $M$ that is larger than the absolute values of all $c_i$, and let $N = d_1 \cdots d_r M$. If $Dy$ is congruent to $c$ modulo $N$, then $d_i$ divides $c_i$ for $i \le r$, because $d_i$ divides $N$. For $i > r$ the integer $c_i$ is divisible by $N$ and its absolute value is smaller than $N$, so $c_i = 0$. Hence $Dy = c$ has an integer solution. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Schrijver's book for the integer solutions of systems of linear equations and for the systems of congruences, compare the statement with it and give the place.

## Depends on

None.

## Proof depends on

- [Computing the Smith normal form of an integer matrix](../../../LinearAlgebra/eigenvalues-and-canonical-forms/canonical-and-normal-forms-of-matrices/smith-normal-form/computing-the-smith-normal-form-of-an-integer-matrix.md)

## Related topics

- [Smith's criterion for the integer solvability of a linear system](smith-solvability-criterion.md)

## Sources

- A. Schrijver, *Theory of Linear and Integer Programming*, Wiley, 1986 (not read; unverified).
