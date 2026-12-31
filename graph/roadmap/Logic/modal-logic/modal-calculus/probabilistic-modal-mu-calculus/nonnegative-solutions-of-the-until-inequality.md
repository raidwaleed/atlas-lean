# Nonnegative solutions of the until inequality on a finite Markov chain

Let $S$ be a finite set and let $P$ be a matrix of rational numbers $P(s,t) \ge 0$, $s, t \in S$, with $\sum_{t \in S} P(s,t) = 1$ for every $s \in S$. Let $A, B \subseteq S$. For a function $x : S \to \mathbb{R}$, define $Fx : S \to \mathbb{R}$ by

$$(Fx)(s) = \begin{cases} 1 & \text{if } s \in B, \\ 0 & \text{if } s \notin A \cup B, \\ \displaystyle\sum_{t \in S} P(s,t)\, x(t) & \text{if } s \in A \setminus B. \end{cases}$$

Let $r_{A,B}$ be the [reachability probability by first-hit path sums](reachability-by-first-hit-path-sums.md). If $x(s) \ge 0$ and $(Fx)(s) \le x(s)$ for every $s \in S$, then $r_{A,B}(s) \le x(s)$ for every $s \in S$.

## Remarks

The function $r_{A,B}$ is itself nonnegative, and $F r_{A,B} = r_{A,B}$ by [the until equation for first-hit path sums](until-equation-for-first-hit-path-sums.md). So $r_{A,B}$ is the least of the nonnegative functions $x$ with $Fx \le x$, and also the least of the nonnegative functions $x$ with $Fx = x$. This is not part of the formal statement.

See [Until probability is the least fixed point](until-probability-is-the-least-fixed-point.md) for the until probability under the path measure of a countable, finitely branching chain.
