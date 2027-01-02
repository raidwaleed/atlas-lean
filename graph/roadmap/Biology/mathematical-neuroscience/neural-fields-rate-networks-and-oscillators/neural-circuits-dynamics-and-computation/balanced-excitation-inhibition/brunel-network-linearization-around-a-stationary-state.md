# Linearization of Brunel's mean-field system around a stationary state

The linear problem for small deviations $(Q_1, n_1)$ from a stationary state $(Q_0, 0)$ of the rescaled mean-field system of Brunel's model A, written for a transmission delay with any bounded law.

**Definition.** Let $\nu_{\mathrm{ext}} > 0$, take a [stationary state](brunel-network-stationary-states.md) with rate $\nu_0 > 0$ and, from the [rescaled form](brunel-network-rescaled-fokker-planck-system.md), the constants $G$, $H$, $y_\theta$, $y_r$ and the stationary profile $Q_0(y) = e^{-y^2} \int_{\max(y, y_r)}^{y_\theta} e^{u^2}\, du$; the time constant $\tau$ and the refractory period $\tau_{rp}$ are those of the [mean-field system](brunel-network-mean-field-fokker-planck-system.md). Write $\mathcal L[q] = \frac12 q'' + (y q)'$. Let $\pi$ be a [probability measure](../../../../../Probability/foundations/probability-measures/is-probability-measure.md) on $[0, \infty)$ with bounded support, the law of the transmission delay, and for a Borel, locally integrable $n_1 \colon \mathbb R \to \mathbb R$ with $\int_{[0, \infty)} |n_1(t - s)|\, \pi(ds) < \infty$ for every $t$ put $(\pi \star n_1)(t) = \int_{[0, \infty)} n_1(t - s)\, \pi(ds)$. The single delay $D$ of the mean-field system is $\pi = \delta_D$, for which $(\pi \star n_1)(t) = n_1(t - D)$.

The *linearization around $(Q_0, 0)$ with delay law $\pi$* is the following linear problem for an $n_1$ as above and a function $Q_1$ on $(-\infty, y_\theta] \times \mathbb R$ that is continuous, continuously differentiable in $t$ and twice continuously differentiable in $y$ on $\{y < y_\theta,\ y \ne y_r\}$, with one-sided $y$-derivatives at $y_r$ and a left $y$-derivative at $y_\theta$:

1. on $y < y_r$ and on $y_r < y < y_\theta$,

    $$
    \tau \frac{\partial Q_1}{\partial t} = \mathcal L[Q_1] + (\pi \star n_1)(t) \Big(G\, Q_0'(y) + \frac{H}{2}\, Q_0''(y)\Big);
    $$

2. at threshold, $Q_1(y_\theta, t) = 0$ and $\dfrac{\partial Q_1}{\partial y}(y_\theta, t) = -n_1(t) + H\, (\pi \star n_1)(t)$;
3. at reset, $Q_1$ is continuous and $\dfrac{\partial Q_1}{\partial y}(y_r^+, t) - \dfrac{\partial Q_1}{\partial y}(y_r^-, t) = -n_1(t - \tau_{rp}) + H\, (\pi \star n_1)(t)$;
4. $Q_1(y, t) \to 0$ and $y\, Q_1(y, t) \to 0$ as $y \to -\infty$.

For $\pi = \delta_D$, items 1 to 3 collect the terms of first order in $\varepsilon$ of the equations of the rescaled form for $Q = Q_0 + \varepsilon Q_1$ and $n = \varepsilon n_1$, and item 4 is the decay condition of the mean-field system in the rescaled variables. For a general $\pi$ they are the same terms after $\nu(t - D)$ is replaced by $\int \nu(t - s)\, \pi(ds)$ in the mean $\mu(t)$ and the variance $\sigma^2(t)$ of the mean-field system. The normalization condition is not part of the problem.

## Depends on

- [Delayed mean-field Fokker–Planck system of Brunel's sparse excitatory–inhibitory network](brunel-network-mean-field-fokker-planck-system.md)
- [Stationary states of Brunel's sparse excitatory–inhibitory network](brunel-network-stationary-states.md)
- [Rescaled form of Brunel's mean-field system around a stationary state](brunel-network-rescaled-fokker-planck-system.md)
- [Probability measure](../../../../../Probability/foundations/probability-measures/is-probability-measure.md)

## Proof depends on

None.

## Expansion

The problem is derived here from the rescaled form. A good expansion compares it with the source's Eqs. (37)–(39) and, for distributed delays, Appendix A.4 (not read; unverified).

## Sources

- N. Brunel, "Dynamics of sparsely connected networks of excitatory and inhibitory spiking neurons", *Journal of Computational Neuroscience* 8(3) (2000), 183–208, <https://doi.org/10.1023/A:1008925309027>, Appendix A.3, Eqs. (37)–(39) (not read; unverified), for the linearization, and Sec. 5.2 and Appendix A.4 (not read; unverified) for distributed delays.

The problem in this form is derived here.
