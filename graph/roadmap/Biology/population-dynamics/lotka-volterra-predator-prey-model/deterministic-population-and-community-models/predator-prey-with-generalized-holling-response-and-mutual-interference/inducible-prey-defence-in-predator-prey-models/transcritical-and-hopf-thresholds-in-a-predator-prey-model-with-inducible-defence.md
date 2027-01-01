# Transcritical bifurcation in a predator–prey model with inducible defence

In the [predator–prey model with inducible defence](predator-prey-model-with-inducible-defence.md), assume $\xi > \delta$ and put $m_{tc} = \xi/\delta - 1$. Taking the half-saturation constant $m$ as bifurcation parameter, the prey-only equilibrium $(1, 0)$ undergoes a transcritical bifurcation at $m_{tc}$, in the following sense. There are an open interval $I$ around $m_{tc}$, a neighbourhood $V$ of $(1, 0)$ and continuously differentiable functions $u^*, v^* : I \to \mathbb{R}$ with $(u^*, v^*)(m_{tc}) = (1, 0)$ and $(v^*)'(m_{tc}) < 0$ such that, for every $m \in I$, the equilibria in $V$ are exactly $(1, 0)$ and $(u^*(m), v^*(m))$. In particular, for $m \in I$ close to $m_{tc}$, the second one has $v^*(m) > 0$ if and only if $m < m_{tc}$. For $m < m_{tc}$ close to $m_{tc}$ the equilibrium $(u^*(m), v^*(m))$ is locally asymptotically stable.

Predators cannot invade at $(1, 0)$ for $m > m_{tc}$ and can for $0 < m < m_{tc}$, where a [coexistence equilibrium](coexistence-equilibrium-under-inducible-defence.md) $E^*$ appears: their invasion rate $\frac{\xi}{m+1} - \delta$ there is negative in the first case and positive in the second. If instead $\xi \le \delta$, then $\frac{\xi}{m+1} - \delta < 0$ for every $m > 0$, and predators never invade.

See also [Predator invasion threshold in a predator–prey model with inducible defence](predator-invasion-threshold-under-inducible-defence.md), [Stability of the prey-only equilibrium under inducible defence](stability-of-the-prey-only-equilibrium-under-inducible-defence.md), [Unstable direction at the prey-only equilibrium under inducible defence](unstable-direction-at-the-prey-only-equilibrium-under-inducible-defence.md) and [Coexistence equilibrium in a predator–prey model with inducible defence](coexistence-equilibrium-under-inducible-defence.md).

## Depends on

- [Predator–prey model with inducible defence](predator-prey-model-with-inducible-defence.md)

## Proof depends on

- [Predator invasion threshold in a predator–prey model with inducible defence](predator-invasion-threshold-under-inducible-defence.md)
- [Lyapunov's indirect method with existence of solutions](../../../../../../Analysis/ordinary-differential-equations/stability-and-bifurcation/lyapunov-s-indirect-method/exists-solution-and-decay-of-cont-diff-a.md)

## Proof sketch

The defence factor equals $1$ at $v=0$, so it does not affect invasion at $E_1=(1,0)$. There the Jacobian is triangular, with eigenvalues $-1$ and $\xi/(m+1)-\delta$, and the second eigenvalue crosses zero at $m_{tc}$. Sotomayor's conditions confirm a transcritical bifurcation.

## Expansion

- The statement on the two branches of equilibria and on the stability of the second one is derived here. A good expansion compares it with the statement in the source.

## Related topics

- [Lotka–Volterra predator–prey model](../../../README.md)

## Sources

- Sangeeta Saha, Swadesh Pal and Roderick Melnik, "The Role of Inducible Defence in Ecological Models: Effects of Nonlocal Intraspecific Competition", *Studies in Applied Mathematics* 156 (2026), e70253, <https://doi.org/10.1111/sapm.70253>. Preprint version: arXiv:2411.10551 (2024), Section 2 (system (eq:det1), Theorems 2.1–2.2), <https://doi.org/10.48550/arXiv.2411.10551>.
