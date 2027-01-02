# The Erdős–Gallai inequalities at the drops of a degree sequence

Let $n \ge 1$ and let $d_1 \ge d_2 \ge \dots \ge d_n \ge 0$ be integers. Put $d_{n+1} = 0$. There is a simple graph with vertices $v_1, \dots, v_n$ in which $v_i$ has [degree](../../graphs-subgraphs-homomorphisms/the-degree-sum-formula/degree.md) $d_i$ for every $i$ if and only if the sum $d_1 + \dots + d_n$ is even and the inequality

$$\sum_{i=1}^{k} d_i \le k(k-1) + \sum_{i=k+1}^{n} \min(d_i, k)$$

holds for every $k \in \{1, \dots, n\}$ with $d_k > d_{k+1}$.

## Expansion

In the Erdős–Gallai theorem it is enough to consider, for each $k$, the set $S$ of the first $k$ vertices, because $d + \min(d, k)$ does not decrease when $d$ grows; for $S = \emptyset$ there is nothing to show. So it is enough to show that the inequality holds for all $k \in \{1, \dots, n\}$ if it holds for those with $d_k > d_{k+1}$. Let $f(k)$ be the right-hand side minus the left-hand side, and $f(0) = 0$. Let $d_{a+1} = \dots = d_b = c$ be a longest block of equal terms among $d_1, \dots, d_n$, that is, one that cannot be made longer. For $a \le k < b$ the difference $f(k+1) - f(k)$ is $2(k - c)$ if $k \ge c$, and it is $m_{k+1} - c - 1$ if $k < c$, where $m_j$ is the number of indices $i \le n$ with $d_i \ge j$. If $b > c$, all these differences are at least $0$, so $f(k) \ge f(a)$ for $a \le k \le b$. If $b \le c$, they do not increase with $k$, so $f(k)$ is at least the smaller one of $f(a)$ and $f(b)$ for $a \le k \le b$. Now $f(a) \ge 0$, as $a = 0$ or $d_a > d_{a+1}$. If $b \le c$, then $c > 0$, so $d_b > d_{b+1}$ and $f(b) \ge 0$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the article of Tripathi and Vijay for the reduced list of Erdős–Gallai inequalities, compare the statement with it, in particular the treatment of the last index and of terms equal to zero, and give the place.

## Depends on

- [Degree at a vertex with finitely many neighbors](../../graphs-subgraphs-homomorphisms/the-degree-sum-formula/degree.md)

## Proof depends on

- [Erdős–Gallai theorem](../erdos-gallai.md)

## Sources

- A. Tripathi and S. Vijay, "A note on a theorem of Erdős & Gallai", *Discrete Mathematics* 265 (2003), 417–420 (not read; unverified).
