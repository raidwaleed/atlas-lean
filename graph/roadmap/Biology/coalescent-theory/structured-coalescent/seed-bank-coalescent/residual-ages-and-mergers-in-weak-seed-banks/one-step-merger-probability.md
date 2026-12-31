# One-step merger probability in the weak seed-bank model

Let $B$ be a random variable on $\{1, \dots, m\}$ with $b_j = \mathbb P(B = j)$ and let $\ell \ge 2$. Consider a step
of the [space-time urn for the weak seed bank](../weak-seed-bank-urn.md) with $N \ge \ell$ individuals per generation
and seed ages distributed as $B$, from a window with $\ell$ balls in the
[configuration](../weak-seed-bank-configuration.md) $x$: $x_j$ of the balls, which stand for ancestral lines, have
residual age $j - 1$, $1 \le j \le m$, and $x_1 + \dots + x_m = \ell$. Put

$$\rho(x) = x_1 \sum_{i=1}^{m-1} x_{i+1} b_i + \binom{x_1}{2} \sum_{i=1}^{m} b_i^2 .$$

As $N \to \infty$ with $x$ and the law of $B$ fixed, the probability that some of these balls merge in this step
is $\rho(x)/N + O(N^{-2})$, and the probability that the number of balls falls by two or more in this step is
$O(N^{-2})$.

For two balls the first probability is exactly $\rho(x)/N$: it is $\sum_j b_j^2 / N$ if both residual ages are $0$
(both balls are relocated and land in the same slot), $b_r / N$ if one residual age is $0$ and the other is $r \ge 1$
(the relocated ball lands on the ball that stays), and $0$ if both are at least $1$.

## Depends on

- [Space-time urn for the weak seed bank](../weak-seed-bank-urn.md)
- [Configuration and ancestor count in the weak seed bank](../weak-seed-bank-configuration.md)

## Proof depends on

- [Bonferroni inequality of odd order for a count](../../../../bioinformatics/sequence-alignment/two-sequence-karlin-altschul-statistics/bonferroni-le-indicator.md)
- [Bonferroni inequality of even order for a count](../../../../bioinformatics/sequence-alignment/two-sequence-karlin-altschul-statistics/indicator-le-bonferroni.md)

## Sources

- I. Kaj, S. M. Krone and M. Lascoux, "Coalescent theory for seed bank models", Journal of Applied Probability 38 (2001), 285–300, <https://doi.org/10.1239/jap/996986745>; author preprint dated 22 September 2000, Section 2, the exact probability of no coalescence in one cell and the order $N^{-2}$ of two or more coalescences (before equation (1)), equations (2)–(3), and equation (7) (the first-order rate $\rho$).
