# One-step recursion for linear TD(0) with independent observations

In the setting of [the mean direction of linear TD(0)](td-mean-direction-is-a-pseudo-gradient.md), with its $h_\theta$, $\theta^*$, $\sigma^2$, $\lVert\cdot\rVert_\Sigma$ and smallest eigenvalue $\omega>0$ of $\Sigma$, let $O_0,O_1,\dots$ be independent stationary observations, let $\theta_0\in\mathbb R^d$ be fixed, let $\alpha_0,\alpha_1,\dots$ be real numbers with $0\le\alpha_t\le(1-\gamma)/8$, and

$$
\theta_{t+1}=\theta_t+\alpha_t\,h_{\theta_t}(O_t).
$$

Then for each fixed $t$ there is a deterministic number $M_t$, depending on $t$, on $\theta_0$, on $r_{\max}$ and on $\alpha_0,\dots,\alpha_{t-1}$, with $\lVert\theta_t\rVert_2\le M_t$ for every outcome; no bound uniform in $t$ is claimed. And for every $t\ge0$

$$
\mathbb E\lVert\theta_{t+1}-\theta^*\rVert_2^2\le\mathbb E\lVert\theta_t-\theta^*\rVert_2^2-\alpha_t(1-\gamma)\,\mathbb E\lVert\theta_t-\theta^*\rVert_\Sigma^2+2\alpha_t^2\sigma^2 .
$$

As $\lVert x\rVert_\Sigma^2\ge\omega\lVert x\rVert_2^2$, it follows that $\mathbb E\lVert\theta_{t+1}-\theta^*\rVert_2^2\le(1-\alpha_t(1-\gamma)\omega)\,\mathbb E\lVert\theta_t-\theta^*\rVert_2^2+2\alpha_t^2\sigma^2$.

## Depends on

- [The mean direction of linear TD(0) is a pseudo-gradient](td-mean-direction-is-a-pseudo-gradient.md)

## Proof depends on

- [The mean direction of linear TD(0) is a pseudo-gradient](td-mean-direction-is-a-pseudo-gradient.md), items 1 and 2
- [Joint law of a finite independent family of random variables](../../../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/joint-distribution-of-independent-variables/map-fun-eq-pi-map.md) and [Fubini's theorem for iterated integrals](../../../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md), for the expectation of a function of $\theta_t$ and of the independent $O_t$

## Expansion

The statement and its proof are derived here; no further steps need pages.

## Sources

- The statement and its proof are derived here.
