# The optimal strict competitive ratio of randomized ski rental in continuous time against an oblivious adversary is $e/(e-1)$

Renting skis costs $1$ per unit of time, and buying them costs $B > 0$, once. The season has a length $T > 0$, a real number that is not known in advance. The strategy with purchase time $x \in [0, \infty]$ rents until time $x$ and buys then if the season has not ended before; $x = \infty$ means that it never buys. Its cost on a season of length $T$ is

$$c(x, T) = \begin{cases} x + B & \text{if } x \le T, \\ T & \text{if } x > T, \end{cases}$$

and the offline optimum is $\min(T, B)$. A randomized strategy is a Borel probability measure $\mu$ on $[0, \infty]$: the purchase time is drawn from $\mu$, and $T$ is fixed before the draw, by an [oblivious adversary](../competitive-analysis/randomized-online-strategies.md). Its expected cost is $C_\mu(T) = \int c(x, T) \, d\mu(x)$.

1. Let $\mu^*$ be the probability measure on $[0, B]$ with density $x \mapsto \dfrac{e^{x/B}}{B (e - 1)}$. Then, for every $T > 0$,

    $$C_{\mu^*}(T) = \frac{e}{e - 1} \min(T, B).$$

2. For every randomized strategy $\mu$ there is a $T > 0$ with

    $$C_\mu(T) \ge \frac{e}{e - 1} \min(T, B).$$

So $e/(e-1)$ is the least real number $\rho$ for which some randomized strategy $\mu$ satisfies $C_\mu(T) \le \rho \min(T, B)$ for every $T > 0$. The ratio is called strict because no additive constant is allowed.

## Remarks

[Optimal randomized competitive ratio of discrete ski rental](optimal-randomized-ski-rental.md) treats whole days and an integer price $B$; the optimal ratio there is at most $e/(e-1)$ and tends to it as $B \to \infty$.

## Expansion

The first part is a computation: for $T \le B$ the purchases up to time $T$ contribute $T e^{T/B}/(e-1)$ to the expected cost and the later ones contribute $T (e - e^{T/B})/(e-1)$, and for $T \ge B$ the expected cost is the same as for $T = B$. For the second part, let $T$ be exponentially distributed with mean $B$. Draw it independently of the purchase time. Then every purchase time $x \in [0, \infty]$ has mean cost exactly $B$, while the mean of $\min(T, B)$ is $B(1 - 1/e)$. If $C_\mu(T)$ were smaller than $\frac{e}{e-1}\min(T, B)$ for every $T > 0$, taking the mean over $T$ would give $B < B$, by Tonelli's theorem. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the article of Karlin, Manasse, McGeoch and Owicki for the optimal randomized strategy in continuous time and its ratio $e/(e-1)$, compare the statement with it and give the place.

## Depends on

- [Randomized online strategies against an oblivious adversary](../competitive-analysis/randomized-online-strategies.md)

## Proof depends on

None.

## Sources

- A. R. Karlin, M. S. Manasse, L. A. McGeoch and S. Owicki, "Competitive randomized algorithms for nonuniform problems", *Algorithmica* 11 (1994), 542–571 (not read; unverified).
