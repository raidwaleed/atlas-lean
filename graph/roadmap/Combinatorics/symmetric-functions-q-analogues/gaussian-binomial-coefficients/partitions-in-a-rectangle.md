# Generating function for partitions in a rectangle

Let $j, k \ge 0$ be integers, and for an integer $n \ge 0$ let $p(j, k, n)$ be the [number of partitions of $n$ with at most $k$ parts](../../integer-partitions/young-diagrams-statistics/compositions-conjugate-partitions-and-dominance/partitions-in-box.md), each of which is at most $j$. The empty partition is the only partition of $0$. Then, in the polynomial ring $\mathbb{Z}[q]$,

$$\sum_{n=0}^{jk} p(j, k, n) \, q^n = \binom{j + k}{k}_q,$$

where the right-hand side is the [Gaussian binomial coefficient](gauss-binom.md) $\binom{M}{k}_Q$ for $M = j + k$ and $Q = q$. Moreover $p(j, k, n) = 0$ for $n > jk$.

## Expansion

Let $G(j, k)$ be the left-hand side. If $j = 0$ or $k = 0$, only the empty partition is counted, and both sides are $1$. Let $j, k \ge 1$. A partition with at most $k$ parts, each of which is at most $j$, has either at most $k - 1$ parts or exactly $k$ parts. In the second case subtract $1$ from each part and discard the zeros. To invert this operation, pad the resulting partition with zeros to length $k$ and add $1$ to every entry. This gives every partition with at most $k$ parts, each of which is at most $j - 1$, exactly once, and the sum becomes smaller by $k$. So $G(j, k) = G(j, k - 1) + q^k G(j - 1, k)$. The Gaussian binomial coefficients satisfy the same recursion, so the equality follows by induction on $j + k$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the book of Andrews and in the first volume of Stanley's book for the generating function of the partitions with a bounded number of bounded parts, compare the statement with it, in particular the definition of the Gaussian binomial coefficient, and give the places.

## Depends on

- [Gaussian binomial coefficient](gauss-binom.md), for the right-hand side
- [Number of partitions in a box](../../integer-partitions/young-diagrams-statistics/compositions-conjugate-partitions-and-dominance/partitions-in-box.md), for the numbers $p(j, k, n)$

## Proof depends on

- [$Q$-Pascal recursion for Gaussian binomial coefficients](gauss-binom-succ-succ.md), for the recursion
- [Diagonal Gaussian binomial coefficients](gauss-binom-self.md), for $j = 0$
- [Gaussian binomial coefficients with $k = 0$](gauss-binom-zero-right.md), for $k = 0$

## Related topics

- [Binary words counted by inversions](../word-inversions/sum-pow-inversion-count-binary.md)

## Sources

- G. E. Andrews, *The Theory of Partitions*, Addison-Wesley, 1976 (not read; unverified).
- R. P. Stanley, *Enumerative Combinatorics*, vol. 1, 2nd ed., Cambridge University Press, 2012 (not read; unverified).
