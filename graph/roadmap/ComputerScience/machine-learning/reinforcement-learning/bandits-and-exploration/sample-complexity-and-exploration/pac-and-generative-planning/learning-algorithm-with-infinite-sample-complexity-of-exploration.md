# A learning algorithm with infinite sample complexity of exploration

Let $M$ be the [Markov decision process with reward distributions](markov-decision-process-with-reward-distributions.md) with one state $s$ and two actions $0$ and $1$ in which every step leads back to $s$ with probability $1$, the reward distribution of action $1$ is the point mass at $1$ and that of action $0$ is the point mass at $0$. Every set of states and every set of actions is measurable. Let $\mathcal A$ be the [learning algorithm, viewed as a non-stationary policy](learning-algorithm-as-a-non-stationary-policy.md), on this state and these actions that takes action $0$ with probability $1$ after every history.

For the discount $\gamma = 1/2$ and the accuracy $\varepsilon = 1$, the [sample complexity of exploration](sample-complexity-of-exploration.md) of $\mathcal A$ is $\infty$ on every run, that is, on every sequence $(s, a_0, r_0, s, a_1, r_1, \dots)$ with $a_t \in \{0, 1\}$ and $r_t \in \mathbb R$.

## Proof sketch

After every history the algorithm receives the reward $0$ at every later time with probability $1$, so the value of continuing it is $0$. The policy that always takes action $1$ has the value $\sum_{k \ge 0} 2^{-k} = 2$, so the optimal value at $s$ is at least $2$. Since $0 < 2 - 1$, every time $t \ge 0$ is counted.
