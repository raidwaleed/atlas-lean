# Implied likelihood of piecewise approximate Bayesian computation

**Setting.** Let $\Theta$ be a measurable space with a measure $d\theta$ and let $\pi : \Theta \to \mathbb{R}$ be a function. Let $\mathcal X$ be a pseudometric space with a measure $m$ on a $\sigma$-algebra of subsets of $\mathcal X$, let $\varepsilon \in \mathbb{R}$, let $p(y \mid z, \theta)$ be a real number for all $y, z \in \mathcal X$ and $\theta \in \Theta$, and let $x_1, \dots, x_n \in \mathcal X$ with $n \ge 1$. Let

$$\tilde p_\varepsilon(y \mid z, \theta) = \frac{1}{m(\bar B(y, \varepsilon))} \int_{\bar B(y, \varepsilon)} p(y' \mid z, \theta)\, dm(y')$$

be the average of $p(\cdot \mid z, \theta)$ over the closed ball $\bar B(y, \varepsilon)$ of radius $\varepsilon$ around $y$. It is read as $0$ if the ball has measure $0$ or $\infty$, or if the function is not integrable on the ball. If the ball $\bar B$ does not belong to the $\sigma$-algebra, $m(\bar B)$ is its outer measure $m^*(\bar B)$, and the integral over $\bar B$ is taken with respect to the measure $E\mapsto m^*(E\cap\bar B)$ on the $\sigma$-algebra. For $2 \le i \le n$ put

$$c_i = \int \tilde p_\varepsilon(x_i \mid x_{i-1}, \vartheta)\,\pi(\vartheta)\, d\vartheta, \qquad \varphi_i^\varepsilon(\theta) = \frac{\tilde p_\varepsilon(x_i \mid x_{i-1}, \theta)\,\pi(\theta)}{c_i}.$$

**Theorem.** Suppose that $c_i \ne 0$ for $2 \le i \le n$. Then for every $\theta \in \Theta$

$$\frac{\pi(\theta)^{2-n} \prod_{i=2}^n \varphi_i^\varepsilon(\theta)}{\int \pi(\vartheta)^{2-n} \prod_{i=2}^n \varphi_i^\varepsilon(\vartheta)\, d\vartheta} = \frac{\pi(\theta) \prod_{i=2}^n \tilde p_\varepsilon(x_i \mid x_{i-1}, \theta)}{\int \pi(\vartheta) \prod_{i=2}^n \tilde p_\varepsilon(x_i \mid x_{i-1}, \vartheta)\, d\vartheta}.$$

Here $\pi(\theta)^{2-n}$ is an integer power with $0^0 = 1$ and $0^k = 0$ for every integer $k \ne 0$, the integral over $\Theta$ of a function that is not integrable is read as $0$, and division by $0$ gives $0$.

See [Piecewise ABC factorisation of the posterior of a discretely observed Markov model](piecewise-abc-factorisation-of-the-posterior-of-a-markov-model.md) for the same factorisation with the densities $p(x_i \mid x_{i-1}, \theta)$ themselves.

## Remarks

The source's claims beyond the statement above. Let $\pi$ be a prior density and $p(\cdot \mid z, \theta)$ the transition density of a Markov process that is observed at $x_1, \dots, x_n$, and suppose that all balls named here are measurable and have positive finite measure. Piecewise approximate Bayesian computation replaces each transition density by its average over a ball around $x_i$, and its likelihood is the product of these averages, one for each transition. Standard approximate Bayesian computation with an $L_p$ ball of radius $\varepsilon$ replaces the likelihood by its average over one ball in the joint data space. The identity of the theorem also holds, with the same proof, when the transition density depends on $i$, as it may for unequally spaced observation times; this is derived here.

## Proof sketch

The factorisation of the posterior holds for the numbers $\tilde p_\varepsilon(y \mid z, \theta)$ in place of $p(y \mid z, \theta)$: if $c_i \ne 0$ for $2 \le i \le n$, then

$$\pi(\theta) \prod_{i=2}^n \tilde p_\varepsilon(x_i \mid x_{i-1}, \theta) = c_2 \cdots c_n\, \pi(\theta)^{2-n} \prod_{i=2}^n \varphi_i^\varepsilon(\theta)$$

for every $\theta$, also where $\pi(\theta) = 0$. The two sides of the theorem are these functions divided by their integrals, and the constant $c_2 \cdots c_n \ne 0$ cancels.

## Sources

- S. R. White, T. Kypraios, S. P. Preston, "Piecewise Approximate Bayesian Computation: fast inference for discretely observed Markov models using a factorised posterior distribution", Statistics and Computing (2015), Section 2, Eqs. (23)–(28), <https://doi.org/10.1007/s11222-013-9432-2>, PMCID PMC4470364.
