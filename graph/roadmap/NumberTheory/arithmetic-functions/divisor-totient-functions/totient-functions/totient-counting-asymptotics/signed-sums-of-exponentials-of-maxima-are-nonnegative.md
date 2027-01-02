# A nonnegative inclusion–exclusion sum of exponentials of maxima

Let $W$ be a finite set, let $w_0,w_1,\dots$ be positive real numbers, and for each $\eta\in W$ let $D_0(\eta),D_1(\eta),\dots$ be nonnegative real numbers such that $\sum_jw_jD_j(\eta)<\infty$. For a nonempty $T\subseteq W$ put $M_j(T)=\max_{\eta\in T}D_j(\eta)$. Then $\sum_jw_jM_j(T)<\infty$ for every such $T$, and

$$
\sum_{\varnothing\ne T\subseteq W}(-1)^{|T|-1}\exp\Bigl(-\sum_{j\ge0}w_jM_j(T)\Bigr)\ \ge\ 0 .
$$

For $W=\varnothing$ the sum is empty and equal to $0$.

## Proof sketch

For each $j$ and $T$, the number $w_jM_j(T)$ is nonnegative and at most $\sum_{\eta\in W}w_jD_j(\eta)$. The set $W$ is finite, so $\sum_jw_jM_j(T)<\infty$.

Fix a finite set $J$ of indices. Let $X_j$, for $j\in J$, be independent random variables, $X_j$ with the exponential distribution of rate $w_j$. For $\eta\in W$ let $B_\eta$ be the box of the points with $X_j\ge D_j(\eta)$ for all $j\in J$. The intersection of the $B_\eta$ with $\eta\in T$ is the box with $X_j\ge M_j(T)$ for all $j\in J$, and its probability is $\exp(-\sum_{j\in J}w_jM_j(T))$. By inclusion and exclusion, with the signs as in [counting a union by its intersections](../../../../../Combinatorics/elementary-enumeration/inclusion-exclusion-principle/counting-a-union-by-its-intersections.md), the probability of the union of the boxes is

$$
\sum_{\varnothing\ne T\subseteq W}(-1)^{|T|-1}\exp\Bigl(-\sum_{j\in J}w_jM_j(T)\Bigr)\ \ge\ 0 .
$$

Let $J$ grow to the set of all indices. The sum over $T$ is finite and each exponent converges, so the inequality holds in the limit.

## Sources

- The statement and its proof are derived here.
