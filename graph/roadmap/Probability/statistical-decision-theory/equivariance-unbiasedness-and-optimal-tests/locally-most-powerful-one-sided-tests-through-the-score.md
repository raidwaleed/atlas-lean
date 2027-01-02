# Locally most powerful one-sided tests through the score

Let $\nu$ be a $\sigma$-finite measure on a measurable space $\mathcal{X}$, let $\Theta \subseteq \mathbb{R}$ be an interval, and let $\theta_0 \in \Theta$ be a point that is not the right end point of $\Theta$. For each $\theta \in \Theta$ let $p_\theta$ be a probability density with respect to $\nu$, and write $\mathbb{E}_\theta$ for the expectation under it. Suppose that $\theta \mapsto p_\theta$ has a right derivative in $L^1(\nu)$ at $\theta_0$, that is, there is a $\nu$-integrable function $\dot p : \mathcal{X} \to \mathbb{R}$ with

$$
\int_{\mathcal{X}} \Bigl| \frac{p_\theta - p_{\theta_0}}{\theta - \theta_0} - \dot p \Bigr|\, d\nu \longrightarrow 0 \qquad \text{as } \theta \downarrow \theta_0 .
$$

Where $p_{\theta_0}(x) > 0$, the quotient $\dot p(x)/p_{\theta_0}(x)$ is the score at $\theta_0$. Let $0 < \alpha < 1$. A test is a measurable function $\phi : \mathcal{X} \to [0, 1]$, where $\phi(x)$ is the probability of rejecting the null hypothesis $\theta = \theta_0$ at $x$.

Then there are $k \in \mathbb{R}$ and $\gamma \in [0, 1]$ such that the test

$$
\phi^\ast(x) = \begin{cases} 1, & \dot p(x) > k\, p_{\theta_0}(x), \\ \gamma, & \dot p(x) = k\, p_{\theta_0}(x), \\ 0, & \dot p(x) < k\, p_{\theta_0}(x), \end{cases}
$$

satisfies $\mathbb{E}_{\theta_0}\phi^\ast = \alpha$. Every test $\phi^\ast$ of this form with $\mathbb{E}_{\theta_0}\phi^\ast = \alpha$ is locally most powerful at level $\alpha$ against $\theta > \theta_0$ in the following sense. For every test $\phi$ with $\mathbb{E}_{\theta_0}\phi \le \alpha$, at least one of these two statements holds:

- $\mathbb{E}_{\theta_0}\phi = \alpha$, and $\phi(x) = \phi^\ast(x)$ for $\nu$-almost every $x$ with $\dot p(x) \ne k\, p_{\theta_0}(x)$;
- there is a $\delta > 0$, which may depend on $\phi$, such that $\theta \in \Theta$ and $\mathbb{E}_\theta\phi < \mathbb{E}_\theta\phi^\ast$ whenever $\theta_0 < \theta < \theta_0 + \delta$.

## Remarks

If $\theta \mapsto p_\theta(x)$ has a right derivative at $\theta_0$ for $\nu$-almost every $x$, this derivative is $\dot p(x)$ for $\nu$-almost every $x$. The score is then the right derivative of $\theta \mapsto \log p_\theta(x)$ at $\theta_0$ for $\nu$-almost every $x$ with $p_{\theta_0}(x) > 0$. This is not part of the statement.

[Asymptotically most powerful tests in LAN models](../../asymptotic-statistics/asymptotic-relative-efficiency-of-tests/asymptotically-most-powerful-tests-in-lan-models.md) concerns sequences of tests in a sequence of experiments, at parameters that approach $\theta_0$ at the rate $1/\sqrt n$. Here the experiment is fixed. This is not part of the statement.

## Expansion

*Existence.* Under the density $p_{\theta_0}$ the score is defined with probability one. A quantile $k$ of its law at $1 - \alpha$ satisfies $P_{\theta_0}(\dot p > k\, p_{\theta_0}) \le \alpha \le P_{\theta_0}(\dot p \ge k\, p_{\theta_0})$, where $P_{\theta_0}$ is the probability measure with density $p_{\theta_0}$, and a suitable $\gamma \in [0, 1]$ gives size $\alpha$.

*Comparison.* By the convergence in $L^1(\nu)$, the power function $\theta \mapsto \mathbb{E}_\theta\phi$ of every test $\phi$ is continuous from the right at $\theta_0$ and has the right derivative $\int_{\mathcal{X}} \phi\, \dot p\, d\nu$ there. If $\mathbb{E}_{\theta_0}\phi < \alpha$, continuity from the right gives the second statement. If $\mathbb{E}_{\theta_0}\phi = \alpha$, the right derivative of the power function of $\phi^\ast$ at $\theta_0$ minus that of $\phi$ is

$$
\int_{\mathcal{X}} (\phi^\ast - \phi)\, \dot p\, d\nu = \int_{\mathcal{X}} (\phi^\ast - \phi)(\dot p - k\, p_{\theta_0})\, d\nu ,
$$

and the integrand on the right is nonnegative at every point. If the integral is positive, the second statement holds. If it is zero, the integrand is zero $\nu$-almost everywhere, and the first statement holds. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Lehmann and Romano's book for locally most powerful tests, compare the statement with it and give the place.

## Depends on

None.

## Proof depends on

None.

## Sources

- E. L. Lehmann and J. P. Romano, "Testing Statistical Hypotheses", *Springer*, 2005, <https://doi.org/10.1007/0-387-27605-X> (not read; unverified).
