# Passage from completed patches to continuous-time intake

For each $n\ge1$ a forager travels for time $T_n\ge0$ and then spends time $t_{I_n}$ in a patch of type $I_n\in\{1,\ldots,k\}$. The pairs $(T_n,I_n)$ are independent and identically distributed with $\mathbb P(I_1=i)=p_i$ and $0 < \mathbb E[T_1]=\tau < \infty$. Travel time may depend on type within a cycle.

For each type $i$ fix a finite $t_i\ge0$ and a nondecreasing function $g_i:[0,\infty)\to[0,\infty)$ with $g_i(0)=0$. The first $s$ time units in a patch of this type yield $g_i(s)$ for $0\le s\le t_i$. Travel yields no gain.

Let $D_n$ and $C_n$ be the total time and gain through the first $n$ patches, with $D_0=C_0=0$. Almost surely, for every real $t\ge0$ there is a last completed index

$$
N(t)=\max\{n\ge0:D_n\le t\}.
$$

This includes every patch completed exactly at $t$, even when several completion times coincide. For $n=N(t)$ the total gain up to time $t$ is

$$
G(t)=C_n+g_{I_{n+1}}\bigl(\max\{0,t-D_n-T_{n+1}\}\bigr).
$$

Almost surely the average gain converges to the long-run intake rate:

$$
\lim_{t\to\infty}\frac{G(t)}{t}
=\frac{\sum_{i=1}^k p_i g_i(t_i)}{\tau+\sum_{i=1}^k p_i t_i}
=E(t_1,\ldots,t_k).
$$

No differentiability or bound on gain per unit time is required.

## Depends on

- [Long-run intake rate](intake-rate.md)
- [Renewal processes](../../../../../Probability/point-processes/renewal-processes/renewal-processes.md), for the convention at simultaneous completions.
- [Independent random variables](../../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)

## Proof depends on

- [Cycle-end time and reward in the patch model](cycle-end-time-and-reward-in-the-patch-model.md)
- [Squeeze theorem for limits in an order topology](../../../../../Analysis/sequences-and-series/limits-of-real-sequences/squeeze.md), for the time and gain between consecutive completions.

## Related results

- [Renewal–reward theorem for cycles of finite mean length](../../../../../Chemistry/chemical-kinetics/ergodic-theorem-for-complex-balanced-reaction-ne/ae-tendsto-occupation-div.md), for strictly increasing completion times and the time integral of a bounded observable.

## Sources

The patch formula is derived here. For the convention on partial cycle rewards, see ATLAS, [Renewal-reward theorem](../../../../../Probability/point-processes/renewal-processes/renewal-reward-theorem.md), and the external reference there (not read; unverified).
