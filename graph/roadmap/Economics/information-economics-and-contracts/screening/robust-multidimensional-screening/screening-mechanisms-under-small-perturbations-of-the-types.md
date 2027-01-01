# Screening mechanisms under small perturbations of the types

Let $(\Theta, X, u)$ be a [screening environment](screening-environment.md), and let $d$ be the metric of $\Theta$. Two probability distributions $\pi$ and $\pi'$ on $\Theta$ are called *$\delta$-close* if $\Theta$ can be partitioned into finitely many disjoint measurable sets $S_1, \dots, S_r$ such that $d(\theta, \theta') < \delta$ whenever $\theta, \theta'$ lie in the same $S_k$, and $\pi(S_k) = \pi'(S_k)$ for each $k$.

For every $\epsilon > 0$ there is $\delta > 0$ such that for every [mechanism](is-mechanism.md) $(x, t)$ there is a mechanism $(\tilde x, \tilde t)$ with

- $\tilde t(\theta') > t(\theta) - \epsilon$ for all $\theta, \theta' \in \Theta$ with $d(\theta, \theta') < \delta$;
- $\int \tilde t\,d\pi' > \int t\,d\pi - \epsilon$ for all probability distributions $\pi$ and $\pi'$ on $\Theta$ that are $\delta$-close.

See also [Continuity of the optimal screening revenue for finitely many types](optimal-screening-profit-is-continuous-and-robust-to-small-type-perturbations.md).

## Sources

- G. Carroll, "Robustness and separation in multidimensional screening", *Econometrica* 85(2) (2017), 453–488: Section 4.1, Lemma 4.3, due to Madarász and Prat (2012).
