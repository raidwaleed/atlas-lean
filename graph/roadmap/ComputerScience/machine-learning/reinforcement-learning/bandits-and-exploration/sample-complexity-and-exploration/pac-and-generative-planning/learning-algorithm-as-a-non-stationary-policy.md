# Learning algorithm as a non-stationary policy

Let $S$ be a set of states and $A$ a set of actions, each with a σ-algebra, and give $\mathbb R$ its Borel sets. A history up to time $t \ge 0$ is a sequence

$$h_t = (s_0, a_0, r_0, s_1, a_1, r_1, \dots, s_{t-1}, a_{t-1}, r_{t-1}, s_t)$$

of states $s_i \in S$, actions $a_i \in A$ and rewards $r_i \in \mathbb R$, so that $h_0 = (s_0)$. The set of histories up to time $t$ has the product σ-algebra.

A learning algorithm with its inputs fixed, viewed as a non-stationary randomized policy, gives for every time $t \ge 0$ a Markov kernel from the histories up to time $t$ to the actions: for every history $h_t$ a probability measure on $A$, the law of the action $a_t$ that the algorithm takes after $h_t$, such that the probability of each measurable set of actions is a measurable function of $h_t$.

See [History-dependent randomized policies and trajectory laws](../../../../../heuristic-search-and-planning/markov-decision-processes/history-dependent-policies/history-dependent-randomized-policies-and-trajectory-laws.md) for policies on histories that record no rewards, and [Law of the run of a learning algorithm](law-of-the-run-of-a-learning-algorithm.md) for the random run of such an algorithm in a process with finitely many states and countably many actions.

## Remarks

The source's claims beyond the statement above.

- The source views an algorithm at time $t$ as a policy that maps the future path to future actions.

## Sources

- A. L. Strehl, L. Li and M. L. Littman, "Reinforcement Learning in Finite MDPs: PAC Analysis", *Journal of Machine Learning Research* 10 (2009), 2413–2444, [jmlr.org](https://jmlr.org/papers/volume10/strehl09a/strehl09a.pdf): Section 1.5 (pp. 2417–2419).
