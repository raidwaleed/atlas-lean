# The core of a convex game as its stable set

Let $v$ be a cooperative game with transferable utility on a finite set $N$ of players, with $v(\emptyset) = 0$. For $x \in \mathbb{R}^N$ and $S \subseteq N$ write $x(S) = \sum_{i \in S} x_i$. An imputation is a vector $x \in \mathbb{R}^N$ with $x(N) = v(N)$ and $x_i \ge v(\{i\})$ for every $i \in N$. An imputation $y$ *dominates* an imputation $x$ if there is a nonempty coalition $S \subseteq N$ with $y_i > x_i$ for every $i \in S$ and $y(S) \le v(S)$. A set $V$ of imputations is a *stable set* of $v$ if no element of $V$ dominates an element of $V$, and every imputation outside $V$ is dominated by an element of $V$.

If $v$ is convex, that is, $v(S) + v(T) \le v(S \cup T) + v(S \cap T)$ for all $S, T \subseteq N$, then the core of $v$ is a stable set of $v$, and it is the only one.

## Expansion

A core allocation $x$ is dominated by no imputation, because $y_i > x_i$ for all $i$ in a nonempty $S$ gives $y(S) > x(S) \ge v(S)$. Let $x$ be an imputation outside the core. Choose a nonempty coalition $S$ for which $\varepsilon = (v(S) - x(S))/|S|$ is largest; then $\varepsilon > 0$. Put $y_i = x_i + \varepsilon$ for $i \in S$, let the players outside $S$ join $S$ one after the other in some order, and give each of them its marginal contribution on joining. Then $y(S) = v(S)$ and $y(N) = v(N)$. For each coalition $T$ the choice of $S$ gives $y(S \cap T) \ge v(S \cap T)$, and the increasing marginal contributions of a convex game give $y(T \setminus S) \ge v(S \cup T) - v(S)$. By convexity the sum of the two lower bounds is at least $v(T)$, so $y$ is in the core, and it dominates $x$ through $S$. Hence the core is a stable set. Every stable set contains the core, whose elements are not dominated. It contains no other imputation, since each of these is dominated by an element of the core. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Shapley's article for the theorem that the core of a convex game is its unique stable set, compare the statement and the definition of domination with it and give the place.

## Depends on

- [Cooperative game with transferable utility](../shapley-value/coop-game.md), for the games
- [Convex game](is-convex.md), for the hypothesis
- [Core allocation](../bondareva-shapley-theorem/is-core-allocation.md), for the core, which is the set of core allocations

## Proof depends on

- [Mem imputations](../bondareva-shapley-theorem/mem-imputations.md), for the fact that core allocations are imputations
- [Convex games have increasing marginal contributions](is-supermodular-on.md), for the lower bound on the payoff outside $S$

## Sources

- L. S. Shapley, *Cores of convex games*, International Journal of Game Theory 1 (1971), 11–26 (not read; unverified).
- J. von Neumann and O. Morgenstern, *Theory of Games and Economic Behavior*, Princeton University Press, 1944 (not read; unverified), for stable sets.
