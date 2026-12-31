# Tanner's inequality for neighbourhoods in a biregular bipartite graph

Let $G$ be a finite simple bipartite graph with nonempty parts $U$ and $W$, in which every vertex of $U$ has degree $a \ge 1$ and every vertex of $W$ has degree $b \ge 1$. Put $n = |U|$, and let $B$ be the real matrix with rows indexed by $U$ and columns indexed by $W$ whose entry at $(u, w)$ is $1$ if $u$ and $w$ are adjacent and $0$ otherwise. The constant vector is an eigenvector of the symmetric matrix $B B^{\mathsf T}$ for the eigenvalue $a b$.

Let $\mu \ge 0$ be a real number such that $\langle x, B B^{\mathsf T} x \rangle \le \mu \langle x, x \rangle$ for every $x \in \mathbb{R}^U$ whose entries have sum $0$. For $n \ge 2$ the least such $\mu$ is the second largest eigenvalue of $B B^{\mathsf T}$, counted with multiplicity.

For $X \subseteq U$ let $N(X) \subseteq W$ be the set of the vertices that are adjacent to a vertex of $X$. Then for every nonempty $X \subseteq U$

$$|N(X)| \ge \frac{a^2 \, |X|}{\mu + (a b - \mu) \, |X| / n}.$$

The denominator is positive.

## Expansion

For $w \in W$ let $y_w$ be the number of neighbours of $w$ in $X$. The number $a b$ is the largest eigenvalue of $B B^{\mathsf T}$, since this matrix has nonnegative entries and all its row sums are $a b$; so for $n \ge 2$ the largest eigenvalue on the vectors with sum $0$ is the second one. One has $\sum_w y_w = a |X|$, and $\sum_w y_w^2 = \langle 1_X, B B^{\mathsf T} 1_X \rangle$. Write $1_X$ as the constant $|X| / n$ plus a vector with sum $0$. The two parts are orthogonal, and $B B^{\mathsf T}$ keeps them orthogonal, so $\sum_w y_w^2 \le a b |X|^2 / n + \mu (|X| - |X|^2 / n)$. Since $y_w = 0$ for $w$ outside $N(X)$, the Cauchy–Schwarz inequality gives $a^2 |X|^2 \le |N(X)| \sum_w y_w^2$, and this is the bound. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the article of Tanner for the lower bound on the size of the neighbourhood of a set of inputs, compare the inequality and the regularity assumptions with it and give the place.

## Depends on

None.

## Proof depends on

- [Cauchy–Schwarz for finite sums](../../../Algebra/big-operators/cauchy-schwarz-for-finite-sums/statement.md)

## Related topics

- [Cut-rank bounds for spectral expanders of positive degree](spectral-expansion-cut-rank.md), which also bounds the neighbourhood of a vertex set in a regular spectral expander

## Sources

- R. M. Tanner, "Explicit concentrators from generalized $N$-gons", *SIAM Journal on Algebraic and Discrete Methods* 5 (1984), 287–293 (not read; unverified).
