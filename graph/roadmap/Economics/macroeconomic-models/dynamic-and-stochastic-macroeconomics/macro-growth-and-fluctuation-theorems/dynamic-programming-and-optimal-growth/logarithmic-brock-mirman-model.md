# Logarithmic Brock–Mirman model with Cobb–Douglas technology and full depreciation

Let $\alpha, \beta \in (0, 1)$ and $k_0 > 0$. On a probability space with a [filtration](../../../../../Probability/martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md) $(\mathcal{F}_t)_{t = 0, 1, 2, \dots}$ let $z_0, z_1, \dots$ be positive random variables, the productivity shocks, such that $z_t$ is $\mathcal{F}_t$-measurable for every $t$ and

$$\sum_{t=0}^{\infty} \beta^t E\,|\log z_t| < \infty.$$

A plan consists of $\mathcal{F}_t$-measurable random variables $c_t \ge 0$ (consumption) and $k_{t+1} \ge 0$ (capital for the next period), $t \ge 0$, with

$$c_t + k_{t+1} \le z_t k_t^{\alpha} \quad \text{almost surely, for every } t \ge 0.$$

Its value is $E \bigl[ \sum_{t=0}^{\infty} \beta^t \log c_t \bigr]$, with $\log 0 = -\infty$. For every plan the positive parts $(\log c_t)^+$ satisfy $\sum_t \beta^t E (\log c_t)^+ < \infty$, so the value is defined in $[-\infty, \infty)$.

The plan that saves the constant share $\alpha\beta$ of output,

$$k_{t+1} = \alpha\beta \, z_t k_t^{\alpha}, \qquad c_t = (1 - \alpha\beta) \, z_t k_t^{\alpha}, \qquad t \ge 0,$$

has the largest value among all plans. Every other plan with this value is almost surely equal to it. The largest value is

$$\frac{\alpha}{1 - \alpha\beta} \log k_0 + \frac{1}{1 - \alpha\beta} \sum_{t=0}^{\infty} \beta^t E \log z_t + \frac{1}{1 - \beta} \Bigl( \log(1 - \alpha\beta) + \frac{\alpha\beta}{1 - \alpha\beta} \log(\alpha\beta) \Bigr).$$

## Expansion

Put $A = \alpha / (1 - \alpha\beta)$. For given output $y$, the sum $\log c + \beta A \log k$ is largest under $c + k \le y$ at $k = \alpha\beta y$ and $c = (1 - \alpha\beta) y$ only. With $y = z_t k_t^{\alpha}$ this bounds $\log c_t + \beta A \log k_{t+1}$ by $A \log k_t$ plus a term that does not depend on the plan. A plan with the value $-\infty$ is worse than the plan with the constant share, whose value is finite. For a plan with a finite value the logarithms of all $c_t$ and $k_t$ are integrable, and summing with the weights $\beta^t$ gives a telescoping bound with the remainder $-\beta^n A \, E \log k_n$. Then $\beta^n E |\log c_n| \to 0$, and $c_n \le z_n k_n^{\alpha}$ shows that the upper limit of the remainder is at most $0$. The plan with the constant share attains equality in each one-period bound, so in the telescoping bound, and its remainder tends to $0$. A plan with the same value has equality almost surely in each one-period bound, so it splits output in the same way. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the book of Stokey, Lucas and Prescott for the stochastic growth model with logarithmic utility and Cobb–Douglas technology, compare the statement and its assumptions on the shocks with it and give the place.

## Depends on

- [Filtrations and stopping times](../../../../../Probability/martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)
- [Expected value of a random variable](../../../../../Probability/foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)

## Proof depends on

- [Monotone convergence theorem](../../../../../MeasureTheory/integration/monotone-convergence-theorem/monotone-convergence-integrals.md)

## Sources

- W. A. Brock and L. J. Mirman, Optimal economic growth and uncertainty: the discounted case, *Journal of Economic Theory* 4 (1972), 479–513 (not read; unverified).
- Nancy L. Stokey, Robert E. Lucas Jr., and Edward C. Prescott, *Recursive Methods in Economic Dynamics*, Harvard University Press, 1989, [doi:10.2307/j.ctvjnrt76](https://doi.org/10.2307/j.ctvjnrt76) (not read; unverified).
