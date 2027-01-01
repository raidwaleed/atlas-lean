# PAC-MDP learning algorithm

A learning algorithm receives as inputs the number $n \ge 0$ of states, the number $m \ge 1$ of actions and three real numbers: a discount factor $\gamma$, an accuracy $\varepsilon$ and a confidence parameter $\delta$. With these inputs it is a [learning algorithm, viewed as a non-stationary policy](learning-algorithm-as-a-non-stationary-policy.md), on the states $\{0, \dots, n - 1\}$ and the actions $\{0, \dots, m - 1\}$, of which every subset is measurable.

**Definition.** The learning algorithm is called PAC-MDP (probably approximately correct in Markov decision processes) when there is a polynomial $p$ in five variables with real coefficients such that, for all $n \ge 0$ and $m \ge 1$, every [Markov decision process with reward distributions](markov-decision-process-with-reward-distributions.md) $M$ on these states and actions, every $0 \le \gamma < 1$, every $\varepsilon > 0$, every $0 < \delta < 1$ and every start state $s_0$, the following holds with probability at least $1 - \delta$ on the [run](law-of-the-run-of-a-learning-algorithm.md) in $M$ from $s_0$ of the algorithm with inputs $n, m, \gamma, \varepsilon, \delta$: its [sample complexity of exploration](sample-complexity-of-exploration.md), for the discount $\gamma$ and the accuracy $\varepsilon$, is a natural number at most

$$p\Bigl(n, m, \frac1\varepsilon, \frac1\delta, \frac1{1 - \gamma}\Bigr).$$

See [Efficient PAC-MDP learning algorithm](efficient-pac-mdp-learning-algorithm.md) for bounds on computation and space as well, and [High-probability bound for an almost surely finite sample complexity of exploration](high-probability-bound-for-finite-sample-complexity-of-exploration.md) for a bound by a constant in one fixed process.

## Remarks

The source's claims beyond the statement above.

- The law of the reward and the law of the next state of a step are given, and nothing is said on how the two are drawn together. With one polynomial for all processes, as above, and no joint law fixed, the definition asks that this polynomial serve every such process under every joint law of the two with the marginals $\mathcal R(s, a)$ and $T(\cdot \mid s, a)$, the laws of the reward and of the next state given the state $s$ and the action $a$, with the run and the values taken under that law. The definition above is narrower, since it takes [independent draws](law-of-the-run-of-a-learning-algorithm.md).
- The source's Definition 2 places the polynomial after $\varepsilon$ and $\delta$. Its Theorems 11 and 16 state bounds on the count by one expression for every process.

## Sources

- A. L. Strehl, L. Li and M. L. Littman, "Reinforcement Learning in Finite MDPs: PAC Analysis", *Journal of Machine Learning Research* 10 (2009), 2413–2444, [jmlr.org](https://jmlr.org/papers/volume10/strehl09a/strehl09a.pdf): Section 1.2 (setting, p. 2416), Definition 2 and the surrounding discussion (Section 1.5, pp. 2417–2419).
