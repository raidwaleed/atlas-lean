# Predator invasion threshold in a predator–prey model with inducible defence

In the [predator–prey model with inducible defence](predator-prey-model-with-inducible-defence.md), assume $\xi > \delta$ and put

$$m_{tc} = \frac{\xi}{\delta} - 1.$$

The *invasion rate* of the predators at the prey-only equilibrium $(1, 0)$ is $\frac{\xi}{m+1} - \delta$, as a function of the half-saturation constant $m$. Then $m_{tc} > 0$, and:

1. for every $m > 0$, the invasion rate is negative if and only if $m > m_{tc}$, and positive if and only if $m < m_{tc}$;
2. at $m = m_{tc}$ the invasion rate is $0$ and its derivative in $m$ is $-\xi/(m_{tc} + 1)^2 < 0$.

See also [Stability of the prey-only equilibrium under inducible defence](stability-of-the-prey-only-equilibrium-under-inducible-defence.md), [Unstable direction at the prey-only equilibrium under inducible defence](unstable-direction-at-the-prey-only-equilibrium-under-inducible-defence.md), [Coexistence equilibrium in a predator–prey model with inducible defence](coexistence-equilibrium-under-inducible-defence.md) and [Transcritical bifurcation in a predator–prey model with inducible defence](transcritical-and-hopf-thresholds-in-a-predator-prey-model-with-inducible-defence.md).

## Remarks

The source's claims beyond the statement above. If $\xi \le \delta$, then $\frac{\xi}{m+1} - \delta < 0$ for every $m > 0$ and predators never invade, since $\frac{\xi}{m+1} < \xi$.

## Sources

- Sangeeta Saha, Swadesh Pal and Roderick Melnik, "The Role of Inducible Defence in Ecological Models: Effects of Nonlocal Intraspecific Competition", *Studies in Applied Mathematics* 156 (2026), e70253, <https://doi.org/10.1111/sapm.70253>. Preprint version: arXiv:2411.10551 (2024), Section 2 (system (eq:det1), Theorems 2.1–2.2), <https://doi.org/10.48550/arXiv.2411.10551>.
