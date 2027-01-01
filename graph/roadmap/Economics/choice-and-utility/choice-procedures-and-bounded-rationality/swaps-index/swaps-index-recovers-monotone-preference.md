# Swaps preferences of monotone choice data

Let $X$ be a finite set. An *observation* is a pair $(A, a)$ with $A \subseteq X$ and $a \in A$. A *collection of observations* $f$ assigns to each observation a number $f(A, a) \ge 0$ with $\sum_{(A, a)} f(A, a) = 1$ (the relative frequency of facing $A$ and choosing $a$). A *preference* is a strict linear order $P$ on $X$. Here $x \mathrel{P} y$ means that $x$ is preferred to $y$. The *weighted number of swaps* of a preference $P$ is

$$\sum_{(A, a)} f(A, a)\, \big|\{x \in A : x \mathrel{P} a\}\big|.$$

A *swaps preference* of $f$ is a preference whose weighted number of swaps is the least among all strict linear orders on $X$; this least value is the *swaps index* $I_S(f)$. The collection $f$ is *$P$-monotone* if $x \mathrel{P} y$ implies

$$\sum_{A \supseteq \{x, y\}} f(A, x) \ge \sum_{A \supseteq \{x, y\}} f(A, y),$$

strictly whenever $\sum_{a \in \{x, y\}} f(\{x, y\}, a) > 0$.

**Theorem.** If $f$ is $P$-monotone, then $P$ is a swaps preference of $f$. If moreover $\sum_{a \in A} f(A, a) > 0$ for every nonempty menu $A \subseteq X$, then $P$ is the unique swaps preference of $f$.

## Sources

- J. Apesteguia and M. A. Ballester, "A measure of rationality and welfare", *Journal of Political Economy* 123(6) (2015), 1278–1310, <https://doi.org/10.1086/683838>, Section II (observations, collections of observations, preferences, the swaps index and swaps preferences) and the recovery analysis that follows (P-monotonicity, Theorem 1 with its proof by adjacent transpositions). The page writes $f(A, a) \ge 0$.
