# Seat lines and the threshold of an apportionment instance

Let $(p, H)$ be an [apportionment instance](apportionment-instance.md) with $n \ge 1$ states. Its *seat lines* are the affine functions

$$\ell_{i,t}(\delta) = \frac{t + \delta}{p_i}, \qquad \delta \in [0, 1],$$

for $i \in \{1, \dots, n\}$ and $t \in \{0, \dots, H - 1\}$; they form a family $L(p, H)$ of $nH$ members indexed by $(i, t)$. For $\delta \in [0, 1]$ the *threshold* is

$$\lambda_H(\delta) = \min\bigl\{\lambda \in \mathbb{R} : |\{(i, t) : \ell_{i,t}(\delta) \le \lambda\}| \ge H\bigr\},$$

the $H$-th smallest of the $nH$ values $\ell_{i,t}(\delta)$ counted with multiplicity.

The same formulas are used for every real $\delta$. For an instance without states, for which the minimum does not exist, $\lambda_H(\delta)$ is read as $0$.

See [Seat lines that meet the threshold of an apportionment instance](seat-lines-that-meet-the-threshold.md), [Vertices of the threshold of an apportionment instance](vertices-of-the-threshold.md) and [Vertices of the h-th smallest value of finitely many affine functions](vertices-of-the-h-th-smallest-value-of-affine-functions.md).

## Remarks

The source's claims beyond the statement above. When the populations are pairwise distinct, the source identifies the graph of $\lambda_H$ with the $(H - 1)$-level of the arrangement of the seat lines: the closure of the edges of the arrangement that have exactly $H - 1$ lines strictly below them.

Two members $(i, t)$ and $(j, t)$ of $L(p, H)$ with the same $t$ coincide as functions when $p_i = p_j$. This is not part of the formal statement.

## Sources

- J. Cembrano, J. Correa, U. Schmidt-Kraepelin, A. Tsigonias-Dimitriadis and V. Verdugo, "New Combinatorial Insights for Monotone Apportionment", *Mathematics of Operations Research*, published online 14 October 2025 (Articles in Advance), <https://doi.org/10.1287/moor.2024.0817>; published version, on J. Correa's page: <http://dii.uchile.cl/~jcorrea/papers/Journals/2025CCSTV.pdf>. Section 3.2 (the family $L(p, H)$ and the threshold $\lambda_H$) and Section 3.3 (the $k$-level of a line arrangement).
