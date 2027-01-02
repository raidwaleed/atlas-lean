# The mean of an invariant measure on the interior of a face is a rest point

Let $n \ge 2$, let $A$ be a real $n \times n$ matrix and $S_n = \{x \in \mathbb R^n : x_i \ge 0, \ \sum_i x_i = 1\}$, and let $\Phi$ be the flow of the [replicator equation](is-solution.md) $\dot x_i = x_i((Ax)_i - x \cdot Ax)$ on $S_n$. Let $I \subseteq \{1, \dots, n\}$ be nonempty, and let $\mu$ be a Borel probability measure on $S_n$ that is invariant under $\Phi$ and gives full mass to the relative interior of the face of $I$:

$$
\mu\{x \in S_n : x_i > 0 \text{ for } i \in I, \ x_i = 0 \text{ for } i \notin I\} = 1 .
$$

Let $\bar x = \int x \, d\mu(x)$ be its mean. Then $\bar x \in S_n$ has the support $I$, it is a [rest point](is-rest-point.md), and

$$
\int x \cdot Ax \, d\mu(x) = \bar x \cdot A \bar x .
$$

So for every $p \in \mathbb R^n$ the function $\Psi(x) = p \cdot Ax - x \cdot Ax$ satisfies $\int \Psi \, d\mu = \Psi(\bar x)$.

## Depends on

- [Solution of the replicator equation](is-solution.md)
- [Rest point of the replicator equation](is-rest-point.md)

## Proof depends on

- [Integrable coboundaries have integral zero](../../../Dynamics/ergodic-theory/invariant-laws-and-extensions/integral-coboundary-eq-zero.md), applied to the time-one map and to the function on $S_n$ equal to $\log x_i$ where $x_i>0$ and to $0$ elsewhere
- [Invariance of the faces of the simplex](eq-zero-of-eq-zero.md) and [present strategies stay present](pos-of-pos.md), for the invariance of the interior of the face
- [Invariance of the simplex (Hofbauer–Sigmund 1998, §7.1)](mem-simplex.md) and [uniqueness of replicator solutions](eq-of-initial.md), for the flow on $S_n$
- [Continuous dependence on initial data for a `C¹` field](../../../Analysis/ordinary-differential-equations/dependence-on-initial-data/continuous-on-solutions-of-cont-diff-on.md) and the [compact return criterion for extending an ODE solution](../../../Analysis/ordinary-differential-equations/existence-and-uniqueness-of-solutions/maximal-solutions-and-global-existence/compact-return-criterion-for-extending-an-ode-solution.md), for a continuous flow defined for all times
- [Fubini's theorem for iterated integrals](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md), for the order of the integrals over time and over $\mu$
- [Rest points equalize fitness on their support](is-rest-point-iff-eq-mean-fitness-on-sup.md)

## Expansion

- Source check: compare with the use of invariant measures in the proof of Theorem 5 of the source below.

## Related topics

- [Zero growth rate in the ecological equations of a species present almost everywhere](../evolutionary-games-graphs-and-within-host-models/evolutionary-dynamics-and-games/growth-rate-eq-zero-of-ae-density-pos.md): the same vanishing of the mean growth rates

## Sources

- J. Hofbauer and K. Sigmund, Evolutionary game dynamics, Bull. Amer. Math. Soc. 40 (2003), 479–519, <https://doi.org/10.1090/S0273-0979-03-00988-1>, Theorem 5 (not read; unverified), as background. The statement in this form and its proof are derived here.
