# The 5/2 bound for Hedge dynamics in affine congestion games

Consider a [congestion game](../../potential-games/congestion-game.md) with finitely many players and finitely many resources. Each player $i$ has a finite nonempty set $S_i$ of strategies, and the delay of each resource $e$ is $d_e(n) = a_e n + b_e$ with $a_e, b_e \ge 0$. Let $c_i(s)$ be the cost of player $i$ at the profile $s$, let $C(s) = \sum_i c_i(s)$ be the social cost, and let $M > 0$ be such that $c_i(s) \le M$ for every player $i$ and every profile $s$.

Let $T \ge 1$ be an integer, and let every player $i$ run [Hedge](../../no-regret-dynamics/learning-dynamics-in-games/hedge-multiplicative-weights-dynamics-in-a-finite-game.md) for $T$ rounds with the learning rate $\eta_i = \sqrt{\ln |S_i| / T}/M$ if $|S_i| \ge 2$, and with any learning rate $\eta_i > 0$ if $|S_i| = 1$. Let $p_i^t$ be the mixed strategy of player $i$ in round $t$, for $t = 1, \dots, T$. The time-averaged outcome distribution is the distribution

$$
\sigma(s) = \frac1T \sum_{t=1}^T \prod_i p_i^t(s_i)
$$

on the profiles $s$. Then, for every profile $s^*$, the expected social cost under $\sigma$ satisfies

$$
\sum_s \sigma(s)\, C(s) \le \tfrac52\, C(s^*) + 3 M \sum_i \sqrt{\ln |S_i| / T} .
$$

## Proof sketch

Combine the [$(5/3, 1/3)$-smoothness of affine congestion games](../is-smooth-of-affine.md) (Roughgarden 2015, Example 2.5) with the repeated extension theorem (Roughgarden 2015, Theorem 3.3, inequality (25); see [Robust price of anarchy for no-regret dynamics](../../no-regret-dynamics/average-social-cost-le.md)), applied to the expected costs under the product distributions of the rounds, with the average regret of each player kept as a separate term: the average cost is at most $\lambda/(1 - \mu) = 5/2$ times $C(s^*)$ plus the sum of the players' average regrets divided by $1 - \mu = 2/3$. A player with one strategy has no regret. For the other players, after rescaling costs to $[0, 1]$, Hedge has average regret at most $2\sqrt{\ln |S_i| / T}$ (see [Each player in Hedge dynamics has vanishing regret](../../no-regret-dynamics/learning-dynamics-in-games/each-player-in-hedge-dynamics-has-vanishing-regret.md), and Lecture 17, Theorem 2.1 and its proof, for the multiplicative weights algorithm), that is, at most $2M\sqrt{\ln |S_i| / T}$ in the original costs, and $\tfrac32 \cdot 2M = 3M$.

## Sources

- Tim Roughgarden, "CS364A: Algorithmic Game Theory, Lecture Notes", Stanford University, Fall 2013, 2013, Lecture 17, Theorem 2.1.
- Tim Roughgarden, "Intrinsic Robustness of the Price of Anarchy", Journal of the ACM, 2015, Example 2.5 and Theorem 3.3.
