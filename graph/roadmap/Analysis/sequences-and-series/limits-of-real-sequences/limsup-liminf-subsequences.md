# Subsequences attaining the limit superior and limit inferior

Let $(x_n)_{n\ge0}$ be a real sequence whose set of values is bounded below and above. There are strictly increasing sequences $(i_k)_{k\ge0}$ and $(j_k)_{k\ge0}$ of natural numbers, not necessarily equal, such that

$$
\lim_{k\to\infty} x_{i_k} = \liminf_{n\to\infty} x_n, \qquad \lim_{k\to\infty} x_{j_k} = \limsup_{n\to\infty} x_n.
$$

Here $\liminf_{n\to\infty} x_n$ is the supremum of the real numbers $c$ with $c\le x_n$ for all sufficiently large $n$, and $\limsup_{n\to\infty} x_n$ is the infimum of the real numbers $c$ with $x_n\le c$ for all sufficiently large $n$.

## Remarks

The source's claims beyond the statement above. For a bounded sequence these two numbers are the limits of the tail infima and tail suprema, as on the page [Limit superior and limit inferior of a bounded real sequence](limsup-liminf.md). For a [bounded](bounded.md) [real sequence](real-sequence.md) $(x_n)_{n\ge1}$ indexed from $1$, apply the statement to $y_n=x_{n+1}$, $n\ge0$: the indices $i_k+1$ and $j_k+1$ give [subsequences](subsequence.md) of $(x_n)_{n\ge1}$ with these limits.

## Proof sketch

Let $a_n=\sup\{x_j:j\ge n\}$ be the [supremum](../../../Order/ordered-sets/preorders-partial-orders-and-bounds/supremum.md) of the tail starting at $n$; the sequence $(a_n)$ is nonincreasing with limit $\limsup_{n\to\infty}x_n$. Put $j_0=0$. For $k\ge1$ choose $j_k\ge j_{k-1}+1$ with $a_{j_{k-1}+1}-x_{j_k}<1/k$; this is possible by [Approximation to a real supremum](../../../SetTheory/number-systems/order-completeness-of-the-real-line/approximation-to-supremum.md), applied to the tail starting at $j_{k-1}+1$. Since $x_{j_k}\le a_{j_k}\le a_{j_{k-1}+1}$, it follows that $0\le a_{j_k}-x_{j_k}<1/k$, so $x_{j_k}$ and $a_{j_k}$ have the same limit. The statement for the limit inferior follows by applying this to $(-x_n)_{n\ge0}$.

## Sources

- Jiří Lebl, [*Basic Analysis I*](https://www.jirka.org/ra/realanal.pdf), v6.3 (15 May 2026; PDF SHA-256 `9c204ae1f1ee1641fa604a6456c0d13db4390db44633ee2df9c9d97b5486b7a6`), §2.3, Theorem 2.3.4, pp. 75–76.
