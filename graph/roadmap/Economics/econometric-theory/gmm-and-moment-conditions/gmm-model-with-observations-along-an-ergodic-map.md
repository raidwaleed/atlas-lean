# Generalized method of moments model with observations along an ergodic map

A *generalized method of moments (GMM) moment model with observations along an ergodic map* consists of the following data.

- Integers $k \ge 1$ and $m \ge k$, and a parameter space $\Theta \subseteq \mathbb{R}^k$.
- A probability space $(\Omega, \mathcal{F}, \mathbb{P})$, a measurable space $\mathcal{W}$ (the sample space) and the observations $W_i = X \circ T^i \colon \Omega \to \mathcal{W}$ for $i = 0, 1, 2, \dots$, where $X \colon \Omega \to \mathcal{W}$ is measurable and $T \colon \Omega \to \Omega$ is an ergodic measure-preserving map; in particular $(W_i)$ is a stationary ergodic sequence.
- A measurable moment function $g \colon \mathcal{W} \times \Theta \to \mathbb{R}^m$ such that $g(W_i, \theta)$ is integrable for every $i$ and every $\theta \in \Theta$.
- A true parameter $\theta_0 \in \Theta$ satisfying *global identification*: for every $i$ and every $\theta \in \Theta$, $\mathbb{E}[g(W_i, \theta)] = 0$ if and only if $\theta = \theta_0$.
- A sequence of random symmetric positive-semidefinite weighting matrices $\hat{W}_n \in \mathbb{R}^{m \times m}$ converging in probability to a deterministic symmetric positive-definite matrix $W$.

The model is called *just-identified* if $m = k$ and *overidentified* if $m > k$.

## Remarks

See [Generalized method of moments estimator for observations along an ergodic map](gmm-estimator-for-observations-along-an-ergodic-map.md).

See [Generalized method of moments model and estimator](gmm-moment-model-and-estimator.md).

## Sources

- Lars Peter Hansen, "Large Sample Properties of Generalized Method of Moments Estimators", *Econometrica* 50(4):1029–1054, 1982, [doi:10.2307/1912775](https://doi.org/10.2307/1912775), Section 2 (pp. 1030–1034).
- Whitney K. Newey and Daniel McFadden, "Chapter 36: Large sample estimation and hypothesis testing", *Handbook of Econometrics*, Vol. 4, Elsevier, 1994, pp. 2111–2245, [doi:10.1016/S1573-4412(05)80005-4](https://doi.org/10.1016/S1573-4412(05)80005-4), Section 1.2 (pp. 2116–2118).
