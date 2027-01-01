# Second moment of an Exp4 arm estimate

Let $K \ge 1$ be a number of arms, $N \ge 1$ a number of experts and $0 < \gamma \le 1$. Fix the advice of the experts
before play, one probability vector on the arms per expert per round, and run
[Exp4](../../multi-armed-bandits/oblivious-adversarial-bandit-model/exp4.md) with the parameter $\gamma$.

Consider a round $t \ge 1$ and a [history](../../multi-armed-bandits/oblivious-adversarial-bandit-model/history.md) of
the earlier rounds, that is, an arm and a real reward for each of the rounds $1, \dots, t - 1$, empty for $t = 1$. For
each arm $a$ let $p_a$ be the probability that Exp4 plays $a$ in round $t$ at this history. Let
$x_1, \dots, x_K \in [0, 1]$ be the rewards of the arms in round $t$. For each arm $j$, write $\hat x_j(a)$ for its
[importance-weighted reward estimate](../../../../online-learning-and-boosting/prediction-with-expert-advice/regret-in-the-experts-setting/importance-estimate.md)
when arm $a$ is drawn: $x_j/p_j$ if $a=j$, and $0$ otherwise. Its second moment over this draw alone satisfies

$$
\sum_{a=1}^K p_a\,\hat x_j(a)^2 \le \frac{x_j}{p_j}.
$$

## Proof sketch

Only the term with $a = j$ can be nonzero, so the left side is $p_j (x_j/p_j)^2 = x_j^2/p_j$, and
$x_j^2 \le x_j$ because $0 \le x_j \le 1$. Equally, $p_a\,\hat x_j(a)^2$ is $p_a$ times the estimate of arm $j$ for
the rewards $x_a^2/p_a$, and [importance weighting is unbiased](../../../../online-learning-and-boosting/prediction-with-expert-advice/regret-in-the-experts-setting/sum-mul-importance-estimate.md).

## Remarks

The source's claims beyond the statement above. By the definition of Exp4, $p_a \ge \gamma/K > 0$ for every arm $a$.

In an
[oblivious bandit](../../multi-armed-bandits/oblivious-adversarial-bandits.md) with rewards $x_{t,j} \in [0, 1]$, the
numbers $x_j$ are the rewards $x_{t,j}$ of round $t$, and the history holds the arms played and the rewards observed
before round $t$.

## Sources

- ATLAS, *Exp4 regret for bandits with expert advice*, “Expansion”, second-moment bound (revision `2f8d162c6681c690a48b8b54104bcc46555379dc`).
  The reference there for Exp4 is P. Auer, N. Cesa-Bianchi, Y. Freund and R. E. Schapire,
  [*The Nonstochastic Multiarmed Bandit Problem*](https://cseweb.ucsd.edu/~yfreund/papers/bandits.pdf),
  SIAM Journal on Computing 32(1) (2002), 48–77, Section 7, Theorem 7.1, authors' copy (not read; unverified).
