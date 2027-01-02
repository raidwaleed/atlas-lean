# The complement of a balanced incomplete block design

Let $B_1, \dots, B_b$ be the blocks of a [$2$-$(v, k, \lambda)$ design](two-design.md) on a set $X$ of $v$ points, and let $r$ be the number of blocks that contain a given point, which is the same for all points. If $v - k \ge 2$, then the complements $X \setminus B_1, \dots, X \setminus B_b$ are the blocks of a $2$-$(v, \, v - k, \, b - 2 r + \lambda)$ design on $X$, in which each point lies in exactly $b - r$ blocks. In particular $b - 2 r + \lambda \ge 1$.

## Expansion

Two distinct points $x$ and $y$ both lie in $X \setminus B_i$ when $B_i$ contains neither of them. There are $r$ blocks with $x$, $r$ blocks with $y$ and $\lambda$ blocks with both, so $b - 2 r + \lambda$ blocks contain neither. This number is the same for all pairs. It is not zero, because the complement of the block $B_1$ has at least two points. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the book of Stinson for the complement of a balanced incomplete block design, compare the parameters and the condition on the block size with the statement and give the place.

## Depends on

- [Balanced incomplete block designs](two-design.md)
- [Parameter relations](parameter-relations.md), for the number $r$

## Proof depends on

None.

## Sources

- D. R. Stinson, *Combinatorial Designs: Constructions and Analysis*, Springer, 2004 (not read; unverified).
