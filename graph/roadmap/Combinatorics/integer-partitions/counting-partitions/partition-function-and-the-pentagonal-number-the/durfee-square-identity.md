# Durfee square identity

For an integer $n \ge 0$ let $p(n)$ be the [number of partitions](partition-function.md) of $n$, with $p(0) = 1$. In the ring $\mathbb{Z}[[q]]$ of formal power series

$$\sum_{n=0}^{\infty} p(n) \, q^n = \sum_{m=0}^{\infty} \frac{q^{m^2}}{(1-q)^2 (1-q^2)^2 \cdots (1-q^m)^2}.$$

The denominators have the constant term $1$, so they are invertible in $\mathbb{Z}[[q]]$. The term for $m = 0$ is $1$. For each $n$ only the terms with $m^2 \le n$ contribute to the coefficient of $q^n$ on the right-hand side.

## Expansion

For a partition $\lambda_1 \ge \dots \ge \lambda_L \ge 1$ let $m$ be the largest integer with $0 \le m \le L$ such that $m = 0$ or $\lambda_m \ge m$. Then the diagram of the partition contains in its corner a square with $m$ rows and $m$ columns, and no larger one. The cells to the right of this square are the diagram of a partition with at most $m$ parts, and the cells below it are the diagram of a partition whose parts are at most $m$. Each choice of two such partitions occurs exactly once. The generating function of the partitions whose parts are at most $m$ is $1 / \bigl( (1-q)(1-q^2) \cdots (1-q^m) \bigr)$. By conjugation it is also the generating function of the partitions with at most $m$ parts. So the partitions with the given $m$ contribute the term for $m$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the book of Andrews and in the book of Hardy and Wright for the identity that is obtained from the Durfee square, compare the statement with it and give the place.

## Depends on

- [The partition function](partition-function.md), for the numbers $p(n)$

## Proof depends on

- [Conjugate partition](../../young-diagrams-statistics/compositions-conjugate-partitions-and-dominance/partition-conjugate.md), for the exchange of rows and columns
- [The correspondence between row lengths and parts](../../young-diagrams-statistics/young-diagrams-and-partitions/the-correspondence-between-row-lengths-and-parts.md), for the diagram of a partition
- [The partition number of zero](partition-function-zero.md), for the constant term

## Related topics

- [Euler's identity for the partition generating function](mk-partition-function-mul-pentagonal-ser.md)

## Sources

- G. E. Andrews, *The Theory of Partitions*, Addison-Wesley, 1976 (not read; unverified).
- G. H. Hardy and E. M. Wright, *An Introduction to the Theory of Numbers*, Oxford University Press, 1938 (not read; unverified).
