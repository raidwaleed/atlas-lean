# Shared gamma frailty model and its marginal hazard

Let $m \ge 1$ be an integer, let $\theta > 0$ and $r_1, \dots, r_m > 0$, and let $\lambda_0 : [0, \infty) \to [0, \infty)$ be a measurable function with

$$
\Lambda_0(t) = \int_0^t \lambda_0(s)\, ds < \infty \qquad \text{for every } t \ge 0 .
$$

Let $Z$ be a random variable that has the gamma distribution with shape $1/\theta$ and rate $1/\theta$, so that $Z$ has mean $1$ and variance $\theta$. Let $T_1, \dots, T_m$ be random variables with values in $[0, \infty]$, on the same probability space as $Z$, that are conditionally independent given $Z$ and satisfy, for $1 \le j \le m$ and every $t \ge 0$,

$$
\mathbb{P}(T_j > t \mid Z) = \exp\bigl(-Z\, r_j\, \Lambda_0(t)\bigr) \qquad \text{almost surely.}
$$

This is the shared gamma frailty model for a cluster of $m$ lifetimes: given the frailty $Z$, which the $m$ members of the cluster share, the lifetime $T_j$ has the hazard $Z\, r_j\, \lambda_0(t)$ at almost every $t \ge 0$. With covariates $x_j \in \mathbb{R}^p$ and a coefficient $\beta \in \mathbb{R}^p$ one takes $r_j = e^{\beta^\top x_j}$.

Then for all $t_1, \dots, t_m \ge 0$

$$
\mathbb{P}(T_1 > t_1, \dots, T_m > t_m) = \Bigl(1 + \theta \sum_{j=1}^{m} r_j\, \Lambda_0(t_j)\Bigr)^{-1/\theta} .
$$

For $1 \le j \le m$ the function $S_j(t) = \mathbb{P}(T_j > t)$ is positive on $[0, \infty)$, there is a measurable $f_j : [0, \infty) \to [0, \infty)$ with $S_j(t) = 1 - \int_0^t f_j(s)\, ds$ for every $t \ge 0$, and the marginal hazard of $T_j$ is

$$
\frac{f_j(t)}{S_j(t)} = \frac{r_j\, \lambda_0(t)}{1 + \theta\, r_j\, \Lambda_0(t)} \qquad \text{for almost every } t \ge 0 .
$$

## Remarks

See [Gamma-Gompertz-Makeham frailty hazard](../../../Biology/population-dynamics/structured-population-models-and-demography/life-tables/variance-in-longevity-from-absorbing-markov-chains/gamma-gompertz-makeham-frailty-hazard.md) for the marginal hazard when a gamma distributed frailty multiplies a Gompertz hazard and a constant is added to the product. This is not part of the statement.

## Expansion

By conditional independence, for $t_1, \dots, t_m \ge 0$ the conditional probability of $\{T_1 > t_1, \dots, T_m > t_m\}$ given $Z$ is almost surely $e^{-sZ}$ with $s = \sum_{j=1}^{m} r_j \Lambda_0(t_j) \ge 0$. The expectation of $e^{-sZ}$ is the Laplace transform of the gamma density at $s$, which is $\bigl(\theta^{-1}/(\theta^{-1} + s)\bigr)^{1/\theta} = (1 + \theta s)^{-1/\theta}$. This is the joint survival function. With all times equal to $0$ it gives $\mathbb{P}(T_1 > 0, \dots, T_m > 0) = 1$, so with the other times equal to $0$ it gives $S_j(t) = (1 + \theta\, r_j \Lambda_0(t))^{-1/\theta} > 0$ for $t \ge 0$.

The function $\Lambda_0$ is absolutely continuous on every bounded interval $[0, b]$ and has the derivative $\lambda_0(t)$ at almost every $t \ge 0$. The function $u \mapsto (1 + \theta\, r_j u)^{-1/\theta}$ is continuously differentiable on $[0, \infty)$ and has a bounded derivative there, so $S_j$ is absolutely continuous on $[0, b]$, and

$$
-S_j'(t) = r_j\, \lambda_0(t)\, \bigl(1 + \theta\, r_j \Lambda_0(t)\bigr)^{-1/\theta - 1} \qquad \text{for almost every } t \ge 0 .
$$

As $S_j(0) = 1$, the right-hand side can be taken for $f_j(t)$, and every other choice agrees with it at almost every $t \ge 0$. Division by $S_j(t)$ gives the marginal hazard. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Hougaard's book for the shared gamma frailty model, compare the joint survival function and the marginal hazard with it and give the places.

## Depends on

- [The real gamma measure with shape and rate parameters](../../distributions/continuous/gamma-and-chi-square-laws/gamma-measures-in-the-shape-rate-convention/the-real-gamma-measure-with-shape-and-rate-param.md)

## Proof depends on

- [Laplace transform of the gamma density](../../distributions/continuous/gamma-and-chi-square-laws/gamma-distribution/gamma-mgf/lintegral-gamma-pdf-mul-exp.md)

## Sources

- D. G. Clayton, "A model for association in bivariate life tables and its application in epidemiological studies of familial tendency in chronic disease incidence", *Biometrika* 65 (1978), 141–151 (not read; unverified).
- P. Hougaard, "Analysis of Multivariate Survival Data", *Springer*, 2000 (not read; unverified).
