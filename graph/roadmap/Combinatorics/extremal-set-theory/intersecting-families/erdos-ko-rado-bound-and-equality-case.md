# The Erdős–Ko–Rado bound for intersecting uniform families and its equality case

Let $k \ge 1$ and $n \ge 2k$ be integers, and let $X$ be a set with $n$ elements. Let $\mathcal{F}$ be a set of subsets of $X$ with exactly $k$ elements each, such that $A \cap B \ne \emptyset$ for all $A, B \in \mathcal{F}$. The set $\mathcal{F}$ may be empty. Then

$$|\mathcal{F}| \le \binom{n - 1}{k - 1}.$$

If $n > 2k$, then equality holds if and only if there is an element $x \in X$ such that $\mathcal{F}$ is the set of all subsets of $X$ with $k$ elements that contain $x$.

## Expansion

For a cyclic order of $X$ consider the $n$ sets of $k$ consecutive elements, called intervals. If the interval $a_1, \dots, a_k$ is in $\mathcal{F}$, then every other interval in $\mathcal{F}$ ends at $a_i$ or begins at $a_{i+1}$ for some $i$ with $1 \le i \le k - 1$. For a given $i$ these two intervals are disjoint, because $n \ge 2k$, so at most one of them is in $\mathcal{F}$. So at most $k$ of the $n$ intervals are in $\mathcal{F}$. Each subset with $k$ elements is an interval of the same number of cyclic orders, so $|\mathcal{F}|$ is at most $k/n$ times the number of all subsets with $k$ elements. This is the bound. Now let $n > 2k$ and suppose that equality holds. Then for every cyclic order exactly $k$ intervals are in $\mathcal{F}$. In the pairs above, if the interval that ends at $a_i$ is in $\mathcal{F}$, then the one that begins at $a_{i+2}$ in the next pair is not, since $n > 2k$. So the chosen intervals are first those that begin at $a_{i+1}$ and then those that end at $a_i$, and the intervals in $\mathcal{F}$ are exactly those that contain one element $x$. If two neighbours different from $x$ exchange their places, only the interval that ends at the first and the one that begins at the second change. The first elements of the $k$ intervals in $\mathcal{F}$ are $k$ consecutive places, and for $k > 1$ a change of at most one of them could only move this row by one place, which would need an exchange with $x$ itself. For $k = 1$ the set $\{x\}$ does not change. So $x$ is the same for all cyclic orders. Every subset with $k$ elements that contains $x$ is an interval of some cyclic order, so it is in $\mathcal{F}$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the article of Erdős, Ko and Rado for the bound and for the case of equality, and in Katona's article for the proof by cyclic orders, compare the statement with them and give the places.

## Depends on

- [Uniform hypergraphs](../uniform-hypergraphs/is-uniform.md)
- [No disjoint pair inside the family](intersecting-set-families/no-disjoint-pair-inside-the-family.md)

## Proof depends on

None.

## Related topics

- [A bound on the union of intersecting families](kleitman-s-bound-for-intersecting-families/a-bound-on-the-union-of-intersecting-families.md)

## Sources

- P. Erdős, Chao Ko and R. Rado, *Intersection theorems for systems of finite sets*, The Quarterly Journal of Mathematics (2) 12 (1961), 313–320 (not read; unverified).
- G. O. H. Katona, *A simple proof of the Erdős–Chao Ko–Rado theorem*, Journal of Combinatorial Theory, Series B 13 (1972), 183–184 (not read; unverified).
