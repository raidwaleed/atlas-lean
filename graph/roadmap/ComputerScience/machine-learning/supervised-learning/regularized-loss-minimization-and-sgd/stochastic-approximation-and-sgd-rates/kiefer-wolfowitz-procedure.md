# The Kiefer–Wolfowitz procedure on the real line

Let $M : \mathbb{R} \to \mathbb{R}$ be differentiable with a Lipschitz continuous derivative, and let $\theta \in \mathbb{R}$ be such that

$$(x - \theta) M'(x) < 0 \qquad \text{for all } x \ne \theta,$$

so that $M$ has its only maximum at $\theta$. Let $(a_n)_{n \ge 1}$ and $(c_n)_{n \ge 1}$ be sequences of positive real numbers with

$$c_n \to 0, \qquad \sum_{n=1}^{\infty} a_n = \infty, \qquad \sum_{n=1}^{\infty} a_n c_n < \infty, \qquad \sum_{n=1}^{\infty} \frac{a_n^2}{c_n^2} < \infty.$$

Let $(\mathcal{F}_n)_{n \ge 1}$ be a [filtration](../../../../../Probability/martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md) on a probability space and let $x_1$ be an $\mathcal{F}_1$-measurable random variable with $E[x_1^2] < \infty$. For $n \ge 1$ let

$$x_{n+1} = x_n + a_n \, \frac{Y_n^+ - Y_n^-}{c_n},$$

where the observations $Y_n^+$ and $Y_n^-$ are integrable $\mathcal{F}_{n+1}$-measurable random variables with

$$E[Y_n^+ \mid \mathcal{F}_n] = M(x_n + c_n), \qquad E[Y_n^- \mid \mathcal{F}_n] = M(x_n - c_n) \qquad \text{almost surely,}$$

and where there is a constant $\sigma$, the same for all $n$, such that the conditional variance of $Y_n^+ - Y_n^-$ given $\mathcal{F}_n$ is at most $\sigma^2$ almost surely. Here the signs are only labels for the points $x_n + c_n$ and $x_n - c_n$; they do not denote positive and negative parts.

Then $x_n \to \theta$ almost surely.

## Expansion

Let $K$ be a Lipschitz constant of $M'$. The quotient $(M(x + c) - M(x - c))/c$ differs from $2M'(x)$ by at most $Kc$. With this, expanding $V_{n+1} = (x_{n+1} - \theta)^2$ gives $E[V_{n+1} \mid \mathcal{F}_n] \le (1 + \beta_n) V_n + \xi_n - 4 a_n |x_n - \theta| \, |M'(x_n)|$, where both numbers $\beta_n$ and $\xi_n$ are at most a constant multiple of $a_n c_n + a_n^2/c_n^2$, since the sequence $(c_n)$ is bounded. The Robbins–Siegmund theorem shows that $V_n$ converges and that the last terms have a finite sum, almost surely. If the limit of $V_n$ were positive, $|x_n - \theta| \, |M'(x_n)|$ would be bounded away from $0$ for all large $n$, and as $\sum a_n = \infty$ this is impossible. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the article of Blum for the almost sure convergence of the Kiefer–Wolfowitz procedure, and in the article of Kiefer and Wolfowitz for the procedure and its conditions on the two sequences; compare the assumptions on the regression function with them and give the places.

## Depends on

- [Conditional expectation given a σ-field](../../../../../Probability/foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/conditional-expectation.md)
- [Filtrations and stopping times](../../../../../Probability/martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)

## Proof depends on

- [Robbins-Monro stochastic approximation and the Robbins-Siegmund theorem](robbins-monro-stochastic-approximation.md), for the Robbins–Siegmund theorem
- [Taking out what is known](../../../../../Probability/foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/cond-exp-mul-of-strongly-measurable-left.md)

## Sources

- J. Kiefer and J. Wolfowitz, *Stochastic estimation of the maximum of a regression function*, Annals of Mathematical Statistics 23 (1952), 462–466 (not read; unverified).
- J. R. Blum, *Approximation methods which converge with probability one*, Annals of Mathematical Statistics 25 (1954), 382–386 (not read; unverified).
