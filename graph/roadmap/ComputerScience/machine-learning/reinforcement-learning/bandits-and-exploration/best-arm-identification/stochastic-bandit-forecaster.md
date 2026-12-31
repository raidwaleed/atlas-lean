# Forecaster for a stochastic bandit

For an integer $k\ge 0$, let $A=\{0,\ldots,k-1\}$ be the arm set and, for each integer $n\ge 0$,
let $H_n=(A\times\mathbb R)^n$ be the space of histories of $n$ pulls and rewards. Give the arms the
discrete $\sigma$-algebra, rewards the Borel $\sigma$-algebra and histories the product
$\sigma$-algebra. A forecaster consists of two sequences of probability kernels from $H_n$ to $A$,
one kernel of each kind for every integer $n\ge 0$:

- the [allocation policy](../multi-armed-bandits/canonical-bandit-model/policy.md) gives the distribution of the arm to pull in round $n+1$;
- the recommendation rule gives the distribution of the arm $J_n$ to recommend after $n$ rounds.

Each kernel assigns a probability distribution to every history, measurably in the history.
Both kernels at $n=0$ take the empty history as input. If $k=0$, no probability distribution on
$A$ is available even for this input, so there is no such forecaster.

See [Simple regret of a forecaster](simple-regret-of-a-forecaster.md) for the recommendation criterion
and [Cumulative regret of a bandit history](cumulative-regret-of-a-history.md) for the allocation criterion.

## Remarks

In the [canonical history law](../multi-armed-bandits/stochastic-k-armed-bandits-canonical-history-law-and-regret.md)
for a stochastic bandit, given the past and the arm just chosen, the next reward has that arm's
fixed law. At any fixed horizon $n$, draw the recommendation from its kernel at the observed
history of $n$ rounds. The kernels do not specify a joint sampling rule for recommendations at different horizons.
This interpretation is not part of the definition.

## Sources

- S. Bubeck, R. Munos and G. Stoltz, *Pure exploration in finitely-armed and continuous-armed bandits*, Theoretical Computer Science 412(19) (2011), 1832–1852; arXiv:0802.2655v6, Section 2, Figure 1, pp. 4–5 (forecaster after positive rounds).
