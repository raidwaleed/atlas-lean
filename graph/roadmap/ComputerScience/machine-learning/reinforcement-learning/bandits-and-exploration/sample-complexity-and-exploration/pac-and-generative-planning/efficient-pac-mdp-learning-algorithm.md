# Efficient PAC-MDP learning algorithm

Fix a model of computation that gives, for every run of a learning algorithm, the number of computation steps that the algorithm makes at each time $t \ge 0$ and the space that it uses up to that time.

**Definition.** A learning algorithm with inputs $n, m, \gamma, \varepsilon, \delta$, as in the definition of a [PAC-MDP learning algorithm](pac-mdp-learning-algorithm.md), is called efficient PAC-MDP when there is a polynomial $p$ in five variables with real coefficients such that, for all $n \ge 0$ and $m \ge 1$, every [Markov decision process with reward distributions](markov-decision-process-with-reward-distributions.md) $M$ on the states $\{0, \dots, n - 1\}$ and the actions $\{0, \dots, m - 1\}$, every $0 \le \gamma < 1$, every $\varepsilon > 0$, every $0 < \delta < 1$ and every start state $s_0$, the following holds with probability at least $1 - \delta$ on the [run](law-of-the-run-of-a-learning-algorithm.md) in $M$ from $s_0$ of the algorithm with these inputs. Its [sample complexity of exploration](sample-complexity-of-exploration.md), for the discount $\gamma$ and the accuracy $\varepsilon$, and, at every time $t \ge 0$, the number of its computation steps at time $t$ and the space that it uses up to time $t$ are at most

$$p\Bigl(n, m, \frac1\varepsilon, \frac1\delta, \frac1{1 - \gamma}\Bigr).$$

## Depends on

- [PAC-MDP learning algorithm](pac-mdp-learning-algorithm.md)
- [Sample complexity of exploration](sample-complexity-of-exploration.md)
- [Markov decision process with reward distributions](markov-decision-process-with-reward-distributions.md)
- [Learning algorithm as a non-stationary policy](learning-algorithm-as-a-non-stationary-policy.md)
- [Law of the run of a learning algorithm](law-of-the-run-of-a-learning-algorithm.md)

## Proof depends on

None.

## Expansion

1. Fix the model of computation: how an algorithm reads real rewards and the real inputs $\gamma$, $\varepsilon$ and $\delta$, how it draws random actions, and what one computation step and one unit of space are.
2. Check against the source that the bounds on the sample complexity, on the computation steps and on the space hold on one event of probability at least $1 - \delta$.

## Remarks

The source's claims beyond the statement above.

- The law of the reward and the law of the next state of a step are given, and nothing is said on how the two are drawn together. With one polynomial for all processes, as above, and no joint law fixed, the definition asks that this polynomial serve every such process under every joint law of the two with the marginals $\mathcal R(s, a)$ and $T(\cdot \mid s, a)$, the laws of the reward and of the next state given the state $s$ and the action $a$, with the run and the values taken under that law. The definition above is narrower, since it takes [independent draws](law-of-the-run-of-a-learning-algorithm.md).
- Efficient learnability in this sense implies efficient learnability under the average-loss criterion, which compares the realized sum of rewards with the expected return of an optimal policy.

## Sources

- A. L. Strehl, L. Li and M. L. Littman, "Reinforcement Learning in Finite MDPs: PAC Analysis", *Journal of Machine Learning Research* 10 (2009), 2413–2444, [jmlr.org](https://jmlr.org/papers/volume10/strehl09a/strehl09a.pdf): Definition 2 and the surrounding discussion (Section 1.5, pp. 2417–2419).
