# Generalized method of moments estimator for observations along an ergodic map

Take a [GMM moment model with observations along an ergodic map](gmm-model-with-observations-along-an-ergodic-map.md) with parameter space $\Theta \subseteq \mathbb{R}^k$, observations $W_0, W_1, W_2, \dots$, moment function $g$ and weighting matrices $\hat{W}_n$. For a sample size $n \ge 1$ let

$$
\bar{g}_n(\theta) = \frac{1}{n} \sum_{i=0}^{n-1} g(W_i, \theta), \qquad \hat{Q}_n(\theta) = \bar{g}_n(\theta)^\top \hat{W}_n\, \bar{g}_n(\theta)
$$

be the *sample moment vector* and the *quadratic criterion* at $\theta \in \Theta$. For a given outcome, a parameter $\hat{\theta}_n \in \Theta$ is called a *GMM estimator* at sample size $n$ when it minimizes the criterion over $\Theta$, that is, when $\hat{Q}_n(\hat{\theta}_n) \le \hat{Q}_n(\theta)$ for every $\theta \in \Theta$.

## Sources

- Lars Peter Hansen, "Large Sample Properties of Generalized Method of Moments Estimators", *Econometrica* 50(4):1029–1054, 1982, [doi:10.2307/1912775](https://doi.org/10.2307/1912775), Section 2 (pp. 1030–1034).
- Whitney K. Newey and Daniel McFadden, "Chapter 36: Large sample estimation and hypothesis testing", *Handbook of Econometrics*, Vol. 4, Elsevier, 1994, pp. 2111–2245, [doi:10.1016/S1573-4412(05)80005-4](https://doi.org/10.1016/S1573-4412(05)80005-4), Section 1.2 (pp. 2116–2118).
