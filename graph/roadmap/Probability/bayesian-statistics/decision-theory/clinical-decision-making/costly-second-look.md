# A second look after a finite signal

**Theorem.** Let $S,Y,D$ be finite sets of states, first signs and actions, with $D$ nonempty. Let $w_{sy}\ge0$ be a weight for each state $s$ and sign $y$, let $L(s,a)$ be a real terminal loss for each $a\in D$, and let $d$ be a real price. The main case is a joint probability mass $w$ and $d\ge0$; neither is needed below.

The observer sees $y$ and may stop or buy exactly one further observation at the fixed cost $d$. It reveals $s$ perfectly without changing it or the available actions or losses. A policy $\pi$ makes these choices from what has been observed: it assigns to each $y$ either an action $a$, taken at once, or a purchase together with a map $f:S\to D$, whose value $f(s)$ is the action taken once $s$ is known. The loss of $\pi$ is the sum over all pairs $(s,y)$ of $w_{sy}$ times $L(s,a)$ if $\pi(y)$ stops with $a$, and times $d+L(s,f(s))$ if $\pi(y)$ buys and then follows $f$. When $w$ is a joint probability mass, this is the expected loss, excluding any price for the first sign.

Put $t_y=\sum_s w_{sy}$ and $p_y(s)=w_{sy}/t_y$, read as $0$ when $t_y=0$. Put $m_y=\min_a\sum_s p_y(s)L(s,a)$ and $v_y=\sum_s p_y(s)\min_a L(s,a)$, taking minima over $D$. Then:

1. For every $y$, $v_y$ is minus the [informed value](../value-of-information-for-finite-decisions/informed-value.md) of the observation that reveals the state, for the weights $p_y(s)$ on the states and the utility $-L$. That is, the joint weight of the state $s$ and the outcome $e\in S$ is $p_y(s)$ if $e=s$ and $0$ otherwise.
2. The least loss over all policies is attained and equals

$$
\sum_{y:t_y>0}t_y\min\{m_y,\ d+v_y\}.
$$

## Remarks

The source's claims beyond the statement above. The option to pay for perfect information can be valuable after one sign and worthless after another. Price that option at the history where it is actually offered, then average over the histories.

After a sign $y$ with $t_y>0$, buying is optimal exactly when $d$ is at most $m_y-v_y$, the [break-even price](break-even-price.md) of the perfect observation at that history. Indeed, after $y$ the best action taken at once costs $t_ym_y$ and the best purchase costs $t_y(d+v_y)$; and $m_y-v_y$ is the least loss without the observation minus the least loss with it, before its price, when the state has the law $p_y$.

## Proof sketch

The signs can be treated one at a time, because a policy chooses its continuation for each sign separately. For $t_y>0$, stopping with a minimizer of the posterior risk costs $t_ym_y$; buying and then taking a minimizer of $L(s,\cdot)$ in each state costs $t_y(d+v_y)$; and no continuation costs less than the smaller of the two. A sign with $t_y=0$ has weight zero in every state and costs nothing whatever is done there.

## Sources

- Poole and Mackworth, *Artificial Intelligence: Foundations of Computational Agents*, 2nd ed. (2017), [§9.3, Example 9.12 and §§9.3.2–3, policies and decision-network elimination](https://www.cs.ubc.ca/~poole/aibook/2e/html2e/ArtInt2e.Ch9.S3.html), and [§9.4, Examples 9.22–23, paid observation and perfect information](https://www.cs.ubc.ca/~poole/aibook/2e/html2e/ArtInt2e.Ch9.S4.html). The formula specializes the finite decision tree to a single optional perfect follow-up.
