# Self-conjugate partitions and partitions into distinct odd parts

Let $n \ge 0$ be an integer. Write a partition of $n$ as a list $\lambda_1 \ge \dots \ge \lambda_L \ge 1$ of integers with sum $n$, where $L \ge 0$; the only partition of $0$ is the empty list. A partition is [self-conjugate](is-self-conjugate.md) if its Young diagram, the set of the pairs $(i, j)$ with $1 \le i \le L$ and $1 \le j \le \lambda_i$, is mapped onto itself when the two coordinates are exchanged.

For a self-conjugate partition $\lambda$ of $n$ let $d$ be the number of the indices $i$ with $1 \le i \le L$ and $\lambda_i \ge i$. Then the map

$$\lambda \longmapsto \bigl( 2(\lambda_1 - 1) + 1, \ 2(\lambda_2 - 2) + 1, \ \dots, \ 2(\lambda_d - d) + 1 \bigr)$$

where the list on the right-hand side is empty for $d = 0$, is a bijection from the set of the self-conjugate partitions of $n$ onto the set of the partitions of $n$ into pairwise different odd parts. In particular the two sets have the same number of elements.

## Expansion

The indices $i$ with $\lambda_i \ge i$ are $1, \dots, d$, and the sequence of the numbers $\lambda_i - i$ with $1 \le i \le d$ is strictly decreasing and nonnegative. Divide the diagram into hooks: the $i$-th hook consists of the cells $(i, j)$ and $(j, i)$ of the diagram with $j \ge i$. By the symmetry of the diagram the $i$-th hook has $2(\lambda_i - i) + 1$ cells, and each cell lies in exactly one hook. So the images are partitions of $n$ into different odd parts. Conversely, let $2 a_1 + 1 > \dots > 2 a_d + 1$ be positive odd numbers with the sum $n$, where $d \ge 0$; for $n = 0$ there are none of them. The cells $(i, j)$ and $(j, i)$ with $1 \le i \le d$ and $i \le j \le i + a_i$ form the diagram of a self-conjugate partition, because $i + a_i$ is weakly decreasing and at least $d$, so that the hooks fill each row from its first cell without gaps; and this is the only one whose image is the given partition. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the book of Hardy and Wright for the theorem on self-conjugate partitions and partitions into unequal odd parts, compare the statement with it and give the place.

## Depends on

- [Self-conjugate partition](is-self-conjugate.md), for the definition by lists
- [A multiset of positive parts](../../counting-partitions/integer-partitions/a-multiset-of-positive-parts.md), for partitions of $n$

## Proof depends on

- [The correspondence between row lengths and parts](../young-diagrams-and-partitions/the-correspondence-between-row-lengths-and-parts.md), for the diagram of a partition

## Related topics

- [Product for partitions into distinct odd parts](../../counting-partitions/overpartitions-into-odd-parts/exists-has-prod-odd-distincts.md)

## Sources

- G. H. Hardy and E. M. Wright, *An Introduction to the Theory of Numbers*, Oxford University Press, 1938 (not read; unverified).
- G. E. Andrews, *The Theory of Partitions*, Addison-Wesley, 1976 (not read; unverified).
