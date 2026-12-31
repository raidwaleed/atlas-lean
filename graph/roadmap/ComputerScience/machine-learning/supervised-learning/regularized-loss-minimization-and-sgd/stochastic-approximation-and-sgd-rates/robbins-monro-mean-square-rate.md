# Mean square rate of the Robbins–Monro procedure with steps a/n

Let $M : \mathbb{R} \to \mathbb{R}$ be a Borel function, let $\alpha, \theta \in \mathbb{R}$, and suppose that there are constants $\kappa > 0$ and $C > 0$ with

$$(x - \theta)(M(x) - \alpha) \ge \kappa (x - \theta)^2 \qquad \text{and} \qquad |M(x) - \alpha| \le C |x - \theta| \qquad \text{for all } x \in \mathbb{R}.$$

Let $(\mathcal{F}_n)_{n \ge 1}$ be a [filtration](../../../../../Probability/martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md) on a probability space, let $a > 0$ and $\sigma \ge 0$, and let $x_1$ be an $\mathcal{F}_1$-measurable random variable with $E[x_1^2] < \infty$. For $n \ge 1$ let

$$x_{n+1} = x_n - \frac{a}{n} (Y_n - \alpha),$$

where the observation $Y_n$ is a square-integrable $\mathcal{F}_{n+1}$-measurable random variable with

$$E[Y_n \mid \mathcal{F}_n] = M(x_n) \qquad \text{and} \qquad E\bigl[ (Y_n - M(x_n))^2 \mid \mathcal{F}_n \bigr] \le \sigma^2 \qquad \text{almost surely.}$$

If $2 a \kappa > 1$, then

$$\limsup_{n \to \infty} \, n \, E\bigl[ (x_n - \theta)^2 \bigr] \le \frac{a^2 \sigma^2}{2 a \kappa - 1}.$$

In particular, $E[(x_n - \theta)^2] = O(1/n)$.

## Expansion

Put $e_n = E[(x_n - \theta)^2]$. Expanding the square and conditioning on $\mathcal{F}_n$ gives $e_{n+1} \le (1 - 2a\kappa/n + a^2 C^2/n^2)\, e_n + a^2 \sigma^2/n^2$. For each number $c$ with $1 < c < 2a\kappa$ the first factor is at most $1 - c/n$ for all large $n$. Chung's lemma with $p = 1$ and $d = a^2 \sigma^2$ bounds the upper limit by $a^2 \sigma^2/(c - 1)$, and $c$ can be taken as close to $2a\kappa$ as one wants. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Chung's article for the bound of the second moment of the error of the Robbins–Monro procedure with steps $a/n$, compare the assumptions on the regression function and on the constant $a$ with it and give the place.

## Depends on

- [Conditional expectation given a σ-field](../../../../../Probability/foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/conditional-expectation.md)
- [Filtrations and stopping times](../../../../../Probability/martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)

## Proof depends on

- [Chung's lemma on recursive inequalities](chung-lemma.md)
- [Taking out what is known](../../../../../Probability/foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/cond-exp-mul-of-strongly-measurable-left.md)

## Sources

- K. L. Chung, *On a stochastic approximation method*, Annals of Mathematical Statistics 25 (1954), 463–483 (not read; unverified).
- H. Robbins and S. Monro, *A stochastic approximation method*, Annals of Mathematical Statistics 22 (1951), 400–407, <https://doi.org/10.1214/aoms/1177729586> (not read; unverified).
