# Sample complexity of reward-free exploration

There are an absolute constant $c>0$ and a reward-free exploration algorithm with the following guarantee. Let $S,A,H$ be positive integers, $0<\varepsilon\le H$ and $0<p<1$. The learner knows the state and action sets $\mathcal S$ and $\mathcal A$ of sizes $S$ and $A$, the horizon $H$, $\varepsilon$ and $p$. The initial distribution $\mu$ and the stage-dependent transition kernels $P_1,\ldots,P_H$ of the episodic MDP are unknown.

For every such MDP the learner uses at most

$$
c\left(\frac{H^5 S^2 A\,\iota}{\varepsilon^2}
       +\frac{S^4 A H^7\,\iota^3}{\varepsilon}\right)
\qquad\text{episodes},\qquad
\iota=\log\frac{SAH}{p\varepsilon},
$$

without observing rewards. With probability at least $1-p$, the same data suffice for all subsequent reward queries, however many are made and even if they are chosen adaptively. Each query specifies deterministic functions $r_h:\mathcal S\times\mathcal A\to[0,1]$ for $h=1,\ldots,H$. For each such $r$ the algorithm returns, without further interaction, a policy $\widehat\pi_r$ satisfying

$$
\mathbb E_{s\sim\mu}\big[V_1^\star(s;r)-V_1^{\widehat\pi_r}(s;r)\big]\le\varepsilon.
$$

Here $V_1^\pi(s;r)$ is the expected sum of the $H$ rewards from state $s$ under the true transitions and a possibly randomized, stage-dependent Markov policy $\pi$. It lies in $[0,H]$, since each $r_h$ is in $[0,1]$. The optimum $V_1^\star(s;r)$ is the supremum of these values over $\pi$. For a deterministic policy, $V_1^\pi$ is the [value of a Markov policy](../value.md); the [optimal value](../optimal-value.md) over deterministic policies is the same $V_1^\star$.

## Depends on

- [Reward-free exploration](../reward-free-exploration.md)
- [Episodic Markov decision process with stage-dependent transitions](../episodic-mdp-with-stage-dependent-transitions.md)
- [Value of a Markov policy in a tabular episodic MDP](../value.md)
- [Optimal value of a tabular episodic MDP](../optimal-value.md)
- [Stochastic policy](../../../stochastic-policies-and-discounted-occupancy/stochastic-policy.md)
- [Value of a stochastic policy in an episodic MDP](../../../offline-policy-evaluation-and-learning/stoch-value.md)
- [Suboptimality of a stochastic policy in an episodic MDP](../../../offline-policy-evaluation-and-learning/sub-opt.md)

## Proof depends on

- [Policy mixture for reward-free exploration](reward-free-policy-mixture.md)
- [Empirical planning after reward-free exploration](reward-free-empirical-planning.md)
- [Coverage and uniform evaluation for reward-free exploration](reward-free-coverage-and-evaluation.md)

## Proof outline

For $A=1$ there is only one policy, and no data are needed. For $A\ge 2$ and $\varepsilon\le 1$, the source's exploration and planning guarantees are combined. For $1<\varepsilon\le H$ these two can give a larger logarithm than $\iota$ in the second term, and a separate argument, independent of the source's proof, gives the bound. The last two items of [Coverage and uniform evaluation for reward-free exploration](reward-free-coverage-and-evaluation.md) describe both parts.

## Related topics

- [Lower bound for reward-free exploration](../reward-free-exploration-lower-bound.md): of order $S^2AH^2/\varepsilon^2$. So the leading term $H^5S^2A/\varepsilon^2$ above is tight in $S$, $A$ and $\varepsilon$, up to logarithmic factors and lower-order terms, and a gap of $H^3$ is left.
- [Regret of modified Monotonic Value Propagation without burn-in](../mvp-regret-without-burn-in.md): the sample complexity derived from it for a single known reward has the order $SAH^3/\varepsilon^2$, up to logarithmic factors. The leading term above is larger, because one dataset must serve every reward function.

## Sources

- C. Jin, A. Krishnamurthy, M. Simchowitz and T. Yu, [*Reward-Free Exploration for Reinforcement Learning*](https://proceedings.mlr.press/v119/jin20d/jin20d.pdf), ICML 2020, PMLR 119, Section 1 (simultaneous guarantee), Section 2 and Protocol 1 (interaction and optimality), Theorem 3.1, equation (3) and the discussion immediately following it (episode count and adaptive queries).
- Jin, Krishnamurthy, Simchowitz and Yu, [published supplement](https://proceedings.mlr.press/v119/jin20d/jin20d-supp.pdf) to the same article, Section C.3 (proof of Theorem 3.1).
