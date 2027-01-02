# Value of continuing a learning algorithm after a history

Let $M$ be a [Markov decision process with reward distributions](markov-decision-process-with-reward-distributions.md), with a finite set $S$ of states and a countable set $A$ of actions, of which every subset is measurable. Let $\mathcal A$ be a [learning algorithm, viewed as a non-stationary policy](learning-algorithm-as-a-non-stationary-policy.md), let $\gamma$ be a real number, and let $h_t = (s_0, a_0, r_0, \dots, s_t)$ be a history up to time $t \ge 0$, a sequence of states, actions and real rewards.

The run of $\mathcal A$ in $M$ continued after $h_t$ is the random infinite sequence that begins with $h_t$ and whose later actions, rewards and states $a_t, r_t, s_{t+1}, a_{t+1}, \dots$ are drawn step by step as in the [run](law-of-the-run-of-a-learning-algorithm.md) of $\mathcal A$ in $M$. The value of continuing $\mathcal A$ after $h_t$ is the expected discounted return

$$V^{\mathcal A_t}(h_t) = \mathbb E\Bigl[\sum_{k \ge 0} \gamma^k r_{t+k}\Bigr]$$

under the law of this continued run. A series that does not converge absolutely is read as $0$, and the expectation of a function that is not integrable is $0$.

See [Sample complexity of exploration](sample-complexity-of-exploration.md) for the comparison of this value with the optimal value along a run, when $0 \le \gamma < 1$ and the set of actions is finite and nonempty.

## Remarks

The source's claims beyond the statement above.

- The source takes $0 \le \gamma < 1$ and writes $V^{\mathcal A_t}_M(s_t)$ for this value, where $s_t$ is the state of the run at time $t$.

## Sources

- A. L. Strehl, L. Li and M. L. Littman, "Reinforcement Learning in Finite MDPs: PAC Analysis", *Journal of Machine Learning Research* 10 (2009), 2413–2444, [jmlr.org](https://jmlr.org/papers/volume10/strehl09a/strehl09a.pdf): Section 1.2 (setting, p. 2416) and Definition 1 (Section 1.5, pp. 2417–2419).
