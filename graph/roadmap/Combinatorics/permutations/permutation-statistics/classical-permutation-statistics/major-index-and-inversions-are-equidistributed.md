# MacMahon's theorem that the major index and the number of inversions are equidistributed on permutations

Let $n \ge 0$ be an integer and let $S_n$ be the set of permutations of $\{0, 1, \dots, n-1\}$. For $\sigma \in S_n$ let $\operatorname{maj}(\sigma)$ be its [major index](../../../integer-partitions/counting-partitions/multifold-partition-diamonds/perm-maj.md), that is, the sum of the integers $p$ with $1 \le p \le n-1$ and $\sigma(p-1) > \sigma(p)$, and let $\operatorname{inv}(\sigma)$ be its [number of inversions](perm-inversion-count.md). Then, as polynomials in $q$ with natural-number coefficients,

$$\sum_{\sigma \in S_n} q^{\operatorname{maj}(\sigma)} = \sum_{\sigma \in S_n} q^{\operatorname{inv}(\sigma)}.$$

In other words, for every integer $r \ge 0$ there are as many permutations in $S_n$ with major index $r$ as with $r$ inversions.

## Expansion

Let $n \ge 1$ and write the elements of $S_n$ in one-line notation. Each of them arises exactly once by inserting the letter $n-1$ into one of the $n$ gaps of the word of an element $\tau$ of $S_{n-1}$, the gaps before the first and after the last letter included. The $n$ insertions into a given $\tau$ increase the major index by $0, 1, \dots, n-1$, each value once: if $\tau$ has $k$ descents, the last gap gives $0$, the gaps at the descents give $1, \dots, k$ from right to left, and the remaining gaps give $k+1, \dots, n-1$ from left to right. So the sum on the left for $n$ is the sum for $n-1$ times $1 + q + \cdots + q^{n-1}$, and the generating function of inversions is the product of the same factors. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Stanley's book for the equidistribution of the major index and the number of inversions, compare the statement with it and give the place.

## Depends on

- [Major index of a permutation](../../../integer-partitions/counting-partitions/multifold-partition-diamonds/perm-maj.md)
- [Number of inversions of a permutation](perm-inversion-count.md)

## Proof depends on

- [Generating function of inversions](sum-x-pow-perm-inversion-count.md)

## Sources

- R. P. Stanley, *Enumerative Combinatorics*, vol. 1, 2nd ed., Cambridge University Press, 2012 (not read; unverified).
