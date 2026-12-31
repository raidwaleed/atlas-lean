# The until equation for first-hit path sums

Let $S$ be a finite set and let $P$ be a matrix of rational numbers $P(s,t) \ge 0$, $s, t \in S$, with $\sum_{t \in S} P(s,t) = 1$ for every $s \in S$. Let $A, B \subseteq S$, and let $r = r_{A,B}$ be the [reachability probability by first-hit path sums](reachability-by-first-hit-path-sums.md). Then, for every $s \in S$,

$$r(s) = \begin{cases} 1 & \text{if } s \in B, \\ 0 & \text{if } s \notin A \cup B, \\ \displaystyle\sum_{t \in S} P(s,t)\, r(t) & \text{if } s \in A \setminus B. \end{cases}$$

See [Nonnegative solutions of the until inequality on a finite Markov chain](nonnegative-solutions-of-the-until-inequality.md) and [The until probability operator](until-probability-operator.md).
