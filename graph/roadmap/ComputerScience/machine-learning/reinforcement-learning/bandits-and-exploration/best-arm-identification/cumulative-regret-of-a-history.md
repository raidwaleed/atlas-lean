# Cumulative regret of a bandit history

Let a stochastic bandit have $k\ge 1$ arms indexed by $0,\ldots,k-1$, with reward probability
laws $P_i$ on $\mathbb R$. Use the [arm means](../multi-armed-bandits/canonical-bandit-model/mean.md)
$\mu_i$, taking the expectation for an integrable reward and zero when the first absolute moment
is infinite. Write $\mu^*=\max_i\mu_i$ for the
[largest mean](../multi-armed-bandits/canonical-bandit-model/max-mean.md).

For an integer $n\ge 0$, let $h=((I_t,X_t))_{t=1}^n$ be a history, with arm $I_t$ and real
reward $X_t$ in round $t$. Its **cumulative regret** is the sum of the gaps of the arms pulled:

$$
R_n(h)=\sum_{t=1}^n(\mu^*-\mu_{I_t}).
$$

The empty sum gives $R_0=0$.

See [Simple regret of a forecaster](simple-regret-of-a-forecaster.md) for the gap of the recommended
arm and [Forecaster for a stochastic bandit](stochastic-bandit-forecaster.md) for the two decision rules.

## Sources

- S. Bubeck, R. Munos and G. Stoltz, *Pure exploration in finitely-armed and continuous-armed bandits*, Theoretical Computer Science 412(19) (2011), 1832–1852; arXiv:0802.2655v6, Section 2, p. 5 (cumulative regret).
