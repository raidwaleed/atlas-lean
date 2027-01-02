# Simple regret of a forecaster

Let $k\ge 1$ be an integer. In a [stochastic bandit](../multi-armed-bandits/canonical-bandit-model/stochastic-bandit.md)
with arms $0,\ldots,k-1$, let $P_i$ be the probability law on $\mathbb R$ of rewards from arm $i$.
For each arm use the [mean](../multi-armed-bandits/canonical-bandit-model/mean.md)

$$
\mu_i=\begin{cases}
\displaystyle\int x\,dP_i(x) & \text{if }\int |x|\,dP_i(x) < \infty,\\
0 & \text{otherwise}.
\end{cases}
$$

Put $\mu^*=\max_i\mu_i$ and $\Delta_i=\mu^*-\mu_i$.

For any integer $n\ge 0$, let $h$ be a [history](../multi-armed-bandits/canonical-bandit-model/history.md)
of $n$ arm–reward pairs and $J_n$ a recommended arm. The **simple regret** of the pair $(h,J_n)$ is

$$
r_n(h,J_n)=\mu^*-\mu_{J_n}=\Delta_{J_n}.
$$

The formula takes the recommended arm as input even when the history is empty.

See [Forecaster for a stochastic bandit](stochastic-bandit-forecaster.md) for the choice of $J_n$
and [Cumulative regret of a bandit history](cumulative-regret-of-a-history.md) for the sum of the gaps of the arms pulled.

## Remarks

In the bounded-reward setting with $k\ge 2$ and each $P_i$ supported on $[0,1]$, one can label
the arms $1,\ldots,k$ instead, adding one to each arm index. These restrictions and this
relabelling are not part of the definition.

## Sources

- S. Bubeck, R. Munos and G. Stoltz, "Pure exploration in finitely-armed and continuous-armed bandits", *Theoretical Computer Science* 412(19) (2011), 1832–1852; arXiv:0802.2655v6, <https://arxiv.org/abs/0802.2655v6>, Section 2, the arms, the forecaster of Figure 1, the simple regret and the cumulative regret (pp. 4–5).
