# Law of the run of a learning algorithm

Let $M$ be a [Markov decision process with reward distributions](markov-decision-process-with-reward-distributions.md), with a finite set $S$ of states and a countable set $A$ of actions, transition probabilities $T(s' \mid s, a)$ and reward distributions $\mathcal R(s, a)$. Every subset of $S$ and of $A$ is measurable. Let $\mathcal A$ be a [learning algorithm, viewed as a non-stationary policy](learning-algorithm-as-a-non-stationary-policy.md), and let $s_0 \in S$.

The run of $\mathcal A$ in $M$ from $s_0$ is the random infinite sequence $(s_0, a_0, r_0, s_1, a_1, r_1, \dots)$ in which, at every time $t \ge 0$,

1. the action $a_t$ is drawn from the law that $\mathcal A$ gives after the history $h_t = (s_0, a_0, r_0, \dots, s_t)$;
2. then the reward $r_t$ is drawn from $\mathcal R(s_t, a_t)$ and, independently, the next state $s_{t+1}$ from $T(\cdot \mid s_t, a_t)$.

Its law is a probability measure on the set of all such sequences of states, actions and real rewards, with the product σ-algebra: the one that the Ionescu–Tulcea theorem gives for these steps.

See [Value of continuing a learning algorithm after a history](value-of-continuing-a-learning-algorithm-after-a-history.md) for the expected discounted return after a history, and [Sample complexity of exploration](sample-complexity-of-exploration.md) for a count along a run.

## Sources

- A. L. Strehl, L. Li and M. L. Littman, "Reinforcement Learning in Finite MDPs: PAC Analysis", *Journal of Machine Learning Research* 10 (2009), 2413–2444, [jmlr.org](https://jmlr.org/papers/volume10/strehl09a/strehl09a.pdf): Section 1.2 (setting, p. 2416).
