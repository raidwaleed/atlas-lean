# Maximal lotteries

Let $C$ be a finite set of candidates and $V$ a finite set of voters. A [ranking profile](../../arrow-s-impossibility-theorem/profile.md) gives each voter $v \in V$ a strict total order $\succ_v$ on $C$, where $a \succ_v b$ means that $v$ ranks $a$ above $b$. Let $M \in \mathbb{R}^{C \times C}$ be the skew-symmetric majority margin matrix, $M_{ab} = \lvert \{v : a \succ_v b\} \rvert - \lvert \{v : b \succ_v a\} \rvert$, the [net preference](../../voting-rules-and-majority-relations/voting-rules/net-preference.md) for $a$ over $b$. Write $\Delta(C)$ for the set of probability distributions on $C$, that is of all $p \in \mathbb{R}^C$ with $p_a \ge 0$ for every $a$ and $\sum_a p_a = 1$, and $e_b \in \mathbb{R}^C$ for the standard basis vector of the candidate $b$.

A *maximal lottery* is a probability distribution $p \in \Delta(C)$ with $p^\top M e_b = \sum_a p_a M_{ab} \ge 0$ for every candidate $b$. Without voters, $M = 0$ and every $p \in \Delta(C)$ is a maximal lottery; without candidates, $\Delta(C)$ is empty and there is none.

## Remarks

Suppose that there is at least one candidate. The maximal lotteries are the maximin strategies of the row player in the symmetric zero-sum game with payoff matrix $M$, in which the row player receives $M_{ab}$; the value of this game is $0$. Maximal lotteries exist, by the minimax theorem. When the number of voters is odd, there is only one. When there is a Condorcet winner, a candidate $a$ with $M_{ab} > 0$ for every other candidate $b$, every maximal lottery gives it probability one.

## Informally uses

- [Von Neumann's minimax theorem over every linearly ordered field](../../../../ComputerScience/algebraic-and-numerical-algorithms/linear-programs-as-symmetric-zero-sum-games/minimax-theorem-over-ordered-fields.md): the existence of maximal lotteries. On that page the row player pays, so it is applied to the payments $-M_{ab}$.

## Sources

- P. C. Fishburn, "Probabilistic social choice based on simple voting comparisons", Review of Economic Studies 51(4) (1984).
- M. Charikar, P. Ramakrishnan, K. Wang, H. Wu, "Breaking the Metric Voting Distortion Barrier", SODA 2024, arXiv:2306.17838.
- For existence, uniqueness and the Condorcet winner in the Remarks: Lean theorem `exists_isMaximalLottery_and_eq_of_odd` in `library/MathlibExt/GameTheory/SocialChoice/MaximalLotteries.lean`.
