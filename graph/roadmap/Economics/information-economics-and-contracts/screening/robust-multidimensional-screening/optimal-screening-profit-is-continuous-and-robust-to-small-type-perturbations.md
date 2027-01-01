# Continuity of the optimal screening revenue for finitely many types

Let $(\Theta, X, u)$ be a [screening environment](screening-environment.md) with a finite set $\Theta$ of types and any compact metric space $X$ of allocations. For a probability distribution $\pi$ on $\Theta$, let $R^\ast(\pi)$ be the [optimal revenue](optimal-revenue.md): the supremum, over the [mechanisms](is-mechanism.md) $(x, t)$, of the expected payment $\int t\,d\pi$, and $0$ when there is no mechanism. Then $R^\ast$ is a continuous function of $\pi$, for the topology of weak convergence of probability distributions.

See also [Screening mechanisms under small perturbations of the types](screening-mechanisms-under-small-perturbations-of-the-types.md).

## Remarks

If $X$ is not empty, then for a screening environment $(\Theta, X, u)$ with $\Theta$ and $X$ finite, the maximum expected payment is a continuous function of $\pi \in \Delta(\Theta)$. The reason is that the supremum $R^\ast(\pi)$ is then attained, also for an infinite $X$: one may raise all payments of a mechanism by the same amount until the participation constraint of some type holds with equality. The incentive constraints of this type and the participation constraints then bound all payments, and the mechanisms with these bounds form a nonempty compact set, on which the expected payment is continuous.

## Sources

- G. Carroll, "Robustness and separation in multidimensional screening", *Econometrica* 85(2) (2017), 453–488: Section 4.1, Lemma 4.2, with the proof in the Appendix.
