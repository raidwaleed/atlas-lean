# High-probability bound for an almost surely finite sample complexity of exploration

Let $M$ be a [Markov decision process with reward distributions](markov-decision-process-with-reward-distributions.md), with a finite set of states and a finite nonempty set of actions, of which every subset is measurable. Let $0 \le \gamma < 1$, let $\mathcal A$ be a [learning algorithm, viewed as a non-stationary policy](learning-algorithm-as-a-non-stationary-policy.md), let $\varepsilon$ be a real number and let $s_0$ be a state. Suppose that the [sample complexity of exploration](sample-complexity-of-exploration.md) of $\mathcal A$, for the discount $\gamma$ and the accuracy $\varepsilon$, is finite almost surely on the [run](law-of-the-run-of-a-learning-algorithm.md) of $\mathcal A$ in $M$ from $s_0$.

Then for every $\delta > 0$ there is a natural number $C$ such that, with probability at least $1 - \delta$ on this run, the sample complexity of exploration is at most $C$.

See [PAC-MDP learning algorithm](pac-mdp-learning-algorithm.md) for the definition with one polynomial for all processes.

## Remarks

The source's claims beyond the statement above. Derived here: the same holds for a run under any joint law of the reward and the next state of a step, with the sample complexity taken under that law, since only the finiteness of the count is used.

## Proof sketch

The events that the sample complexity is at most $C$ grow with $C$, and their union is the event that it is finite, which has probability $1$. By continuity of the measure from below, their probabilities tend to $1$ as $C \to \infty$. Since $1 > 1 - \delta$, one of them is at least $1 - \delta$.
