# Markov decision process with reward distributions

Let $S$ be a finite set, whose elements are called states, and let $A$ be a set, whose elements are called actions. A Markov decision process with reward distributions on $S$ and $A$ consists of

- transition probabilities $T(s' \mid s, a) \ge 0$ for all $s, s' \in S$ and $a \in A$, with $\sum_{s' \in S} T(s' \mid s, a) = 1$ for every state $s$ and every action $a$;
- for every state $s$ and every action $a$, a probability measure $\mathcal R(s, a)$ on the Borel sets of $\mathbb R$, the reward distribution, under which the reward lies in $[0, 1]$ almost surely.

Its mean reward for action $a$ in state $s$ is

$$R(s, a) = \int r \, \mathcal R(s, a)(dr).$$

See [Markov decision process](../../../../../heuristic-search-and-planning/value-iteration/mdp.md) for processes in which each state and action have one fixed reward, and [Law of the run of a learning algorithm](law-of-the-run-of-a-learning-algorithm.md) for the random run of an algorithm in such a process when the set of actions is countable.

## Remarks

The source's claims beyond the statement above.

- The source takes the set of actions finite, counts a discount factor $0 \le \gamma < 1$ among the data of the process, and writes $S$ and $A$ also for the numbers of states and of actions.

## Sources

- A. L. Strehl, L. Li and M. L. Littman, "Reinforcement Learning in Finite MDPs: PAC Analysis", *Journal of Machine Learning Research* 10 (2009), 2413–2444, [jmlr.org](https://jmlr.org/papers/volume10/strehl09a/strehl09a.pdf): Section 1.2 (setting, p. 2416).
