# Piecewise ABC factorisation of the posterior of a discretely observed Markov model

**Setting.** Let $\Theta$ be a measurable space with a measure $d\theta$, let $\pi : \Theta \to \mathbb{R}$ be a function, let $\pi(y \mid z, \theta)$ be a real number for all states $y, z$ of a set $\mathcal X$ and all $\theta \in \Theta$, and let $x_1,\dots,x_n \in \mathcal X$ with $n \ge 1$. Put

$$\pi(x \mid \theta) = \prod_{i=2}^n \pi(x_i \mid x_{i-1}, \theta), \qquad Z = \int \pi(x \mid \vartheta)\,\pi(\vartheta)\,d\vartheta, \qquad c_i = \int \pi(x_i \mid x_{i-1},\vartheta)\,\pi(\vartheta)\,d\vartheta \quad (2 \le i \le n),$$

and suppose that the integrands are integrable and that $Z > 0$ and $c_i > 0$ for $2 \le i \le n$. The posterior and the posteriors given one transition are

$$\pi(\theta \mid x) = \frac{\pi(x \mid \theta)\,\pi(\theta)}{Z}, \qquad \varphi_i(\theta) = \frac{\pi(x_i \mid x_{i-1},\theta)\,\pi(\theta)}{c_i} \quad (2 \le i \le n).$$

**Theorem (factorisation).** There is a constant $C > 0$ such that for every $\theta \in \Theta$

$$\pi(\theta \mid x) = C\, \pi(\theta)^{2-n}\prod_{i=2}^n \varphi_i(\theta),$$

where $\pi(\theta)^{2-n}$ is an integer power, with $0^0 = 1$ and $0^k = 0$ for every integer $k \ne 0$.

See [Gaussian posterior estimate of piecewise approximate Bayesian computation](gaussian-posterior-estimate-of-piecewise-abc.md) for Gaussian estimates of the factors, [Implied likelihood of piecewise approximate Bayesian computation](implied-likelihood-of-piecewise-abc.md) for the factors that approximate Bayesian computation samples, and [Kernel density estimates of the factors in piecewise approximate Bayesian computation](kernel-density-estimates-of-the-factors-in-piecewise-abc.md) for kernel estimates of the factors.

## Remarks

The source's claims beyond the statement above.

- **Model.** The parameter $\theta \in \mathbb{R}^d$ has prior density $\pi(\theta)$, the $x_i = x(t_i)$ are observations of a Markov process, $\pi(x_i \mid x_{i-1}, \theta)$ is its transition density, and $\pi(x \mid \theta)$ is the likelihood without the contribution of $x_1$. Prior densities are taken with respect to Lebesgue measure on $\mathbb{R}^d$, and transition densities with respect to Lebesgue measure on $\mathbb{R}^k$ or, for states in $\mathbb{Z}^k$, with respect to counting measure. If the times $t_i$ are not equally spaced, or the process is not homogeneous in time, the transition density may depend on $i$; in that case the theorem applies to the states $(x_i, t_i)$ in place of $x_i$.
- **Piecewise ABC (PW-ABC).** For each $i$, draw $\theta^* \sim \pi$, simulate $y_i \sim \pi(\cdot \mid x_{i-1},\theta^*)$ and accept if $\|y_i - x_i\| \le \varepsilon$; if the probability of acceptance is positive, the accepted draws sample an ABC approximation $\varphi_i^{\varepsilon}$ of $\varphi_i$, with no summary statistic needed because each factor involves a single data point. Estimate each factor density, multiply, multiply by $\pi(\theta)^{2-n}$, and normalise if the integral is finite and positive.

## Proof sketch

If $\pi(\theta) \ne 0$, then $\pi(x_i \mid x_{i-1}, \theta) = c_i\,\varphi_i(\theta)/\pi(\theta)$ for $2 \le i \le n$. Substituting this into $\pi(x \mid \theta)$ and multiplying by $\pi(\theta)/Z$ gives

$$\pi(\theta \mid x) = \frac{\pi(\theta)}{Z} \prod_{i=2}^n \frac{c_i\,\varphi_i(\theta)}{\pi(\theta)} = C\,\pi(\theta)^{1-(n-1)} \prod_{i=2}^n \varphi_i(\theta), \qquad C = \frac{c_2 \cdots c_n}{Z}.$$

If $\pi(\theta) = 0$, both sides of the factorisation are $0$: for $n \ge 2$ the factors $\varphi_i(\theta)$ are $0$, and for $n = 1$ the power is $\pi(\theta)^1 = 0$.

## Sources

- S. R. White, T. Kypraios, S. P. Preston, "Piecewise Approximate Bayesian Computation: fast inference for discretely observed Markov models using a factorised posterior distribution", Statistics and Computing (2015), Section 2, Eqs. (1)–(3), (6)–(11), (19)–(21) and (25)–(28), <https://doi.org/10.1007/s11222-013-9432-2>, PMCID PMC4470364.
