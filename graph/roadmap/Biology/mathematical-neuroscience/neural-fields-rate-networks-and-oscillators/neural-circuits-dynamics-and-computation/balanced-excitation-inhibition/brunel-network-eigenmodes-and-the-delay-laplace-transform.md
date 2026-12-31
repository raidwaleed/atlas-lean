# Eigenmodes of the linearized Brunel system depend on the delay only through its Laplace transform

**Lemma.** In the [linearization around a stationary state](brunel-network-linearization-around-a-stationary-state.md) with delay law $\pi$, extended to complex-valued $Q_1$ and $n_1$, let $\lambda \in \mathbb C$ and put

$$
\Pi(\lambda) = \int_{[0, \infty)} e^{-\lambda s}\, \pi(ds),
$$

finite because $\pi$ has bounded support; for a single delay, $\pi = \delta_D$ and $\Pi(\lambda) = e^{-\lambda D}$. Let $q \colon (-\infty, y_\theta] \to \mathbb C$ be continuous, twice continuously differentiable on $\{y < y_\theta,\ y \ne y_r\}$, with one-sided derivatives at $y_r$ and a left derivative at $y_\theta$. Then $Q_1(y, t) = e^{\lambda t} q(y)$ and $n_1(t) = e^{\lambda t}$ solve the linearization if and only if

$$
\lambda \tau\, q = \frac12 q'' + (y q)' + \Pi(\lambda) \Big(G\, Q_0' + \frac{H}{2}\, Q_0''\Big) \qquad \text{on } y < y_r \text{ and on } y_r < y < y_\theta,
$$

with $q(y_\theta) = 0$, $q'(y_\theta) = -1 + H\, \Pi(\lambda)$, $q$ continuous at $y_r$, $q'(y_r^+) - q'(y_r^-) = -e^{-\lambda \tau_{rp}} + H\, \Pi(\lambda)$, and $q(y) \to 0$, $y\, q(y) \to 0$ as $y \to -\infty$.

So the delay law enters the eigenmode problem only through $\Pi(\lambda)$: with distributed delays it is the single-delay problem with $e^{-\lambda D}$ replaced by $\Pi(\lambda)$.

## Depends on

- [Linearization of Brunel's mean-field system around a stationary state](brunel-network-linearization-around-a-stationary-state.md)

## Proof depends on

None.

## Expansion

The lemma is derived here. A good expansion compares it with the source's Eq. (40) and Appendix A.4 (not read; unverified).

## Sources

- N. Brunel, "Dynamics of sparsely connected networks of excitatory and inhibitory spiking neurons", *Journal of Computational Neuroscience* 8(3) (2000), 183–208, <https://doi.org/10.1023/A:1008925309027>, Appendix A.3, Eq. (40) (not read; unverified), for the eigenmode equation with a single delay, and Appendix A.4 (not read; unverified) for distributed delays.

The lemma is derived here.
