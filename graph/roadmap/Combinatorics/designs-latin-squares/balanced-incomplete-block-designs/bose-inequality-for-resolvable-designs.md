# Bose's inequality for resolvable block designs

Let $B_1, \dots, B_b$ be the blocks of a [$2$-$(v, k, \lambda)$ design](two-design.md) on a set $X$ of $v$ points, and let $r$ be the number of blocks that contain a given point, which is the same for all points. Suppose that the design is *resolvable*, and fix a resolution: a partition of the index set $\{1, \dots, b\}$ into classes such that, for each class, every point lies in exactly one block $B_i$ with $i$ in the class. Then

$$b \ge v + r - 1.$$

Equality holds if and only if the resolution is *affine*, that is, there is a number $m$ such that $|B_i \cap B_j| = m$ for all $i$ and $j$ in different classes. In the case of equality $m = k^2 / v$.

## Expansion

Each class has $v / k$ blocks, and there are $r$ classes; $r \ge 2$, because $k < v$. Fix an index $i$, and let $j$ run through the $b - v / k$ indices in the other classes. Counting the points of $B_i$, and the ordered pairs of distinct points of $B_i$, in the blocks $B_j$ gives

$$\sum_j |B_i \cap B_j| = k (r - 1), \qquad \sum_j |B_i \cap B_j| \bigl( |B_i \cap B_j| - 1 \bigr) = k (k - 1) (\lambda - 1).$$

The mean of the numbers $|B_i \cap B_j|$ is therefore $k^2 / v$, and with $b k = v r$ and $\lambda (v - 1) = r (k - 1)$ one gets

$$\sum_j \Bigl( |B_i \cap B_j| - \frac{k^2}{v} \Bigr)^2 = \frac{k^2 (v - k)}{v (v - 1)} \, (b - v - r + 1).$$

The left side is not negative, and it is zero exactly when all the numbers $|B_i \cap B_j|$ are equal to $k^2 / v$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the article of Bose for the inequality between the numbers of blocks, points and replications of a resolvable design and for the case of equality, compare the statement with it and give the place.

## Depends on

- [Balanced incomplete block designs](two-design.md)
- [Parameter relations](parameter-relations.md), for the number $r$

## Proof depends on

- [Parameter relations](parameter-relations.md)

## Related topics

- [Fisher's inequality](fisher-inequality.md)

## Sources

- R. C. Bose, "A note on the resolvability of balanced incomplete block designs", *Sankhyā* 6 (1942), 105–110 (not read; unverified).
- D. R. Stinson, *Combinatorial Designs: Constructions and Analysis*, Springer, 2004 (not read; unverified).
