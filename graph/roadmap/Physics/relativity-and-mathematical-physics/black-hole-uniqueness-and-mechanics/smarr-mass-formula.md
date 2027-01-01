# Smarr's mass formula

Setting: signature $(-,+,+,+)$, units $G=c=1$. Let $M>0$, $a$ and $Q$ be real numbers with $a^2+Q^2\le M^2$. The Kerr–Newman black hole with mass $M$, specific angular momentum $a$ and charge $Q$ has, in Boyer–Lindquist coordinates $(t,r,\theta,\phi)$, the metric

$$
g=-\frac{\Delta-a^2\sin^2\theta}{\Sigma}\,dt^2-\frac{2a\sin^2\theta\,(r^2+a^2-\Delta)}{\Sigma}\,dt\,d\phi+\frac{(r^2+a^2)^2-\Delta a^2\sin^2\theta}{\Sigma}\sin^2\theta\,d\phi^2+\frac{\Sigma}{\Delta}\,dr^2+\Sigma\,d\theta^2
$$

and the potential

$$
\mathcal{A}=-\frac{Qr}{\Sigma}\left(dt-a\sin^2\theta\,d\phi\right),\qquad \Sigma=r^2+a^2\cos^2\theta,\qquad \Delta=r^2-2Mr+a^2+Q^2 .
$$

Its angular momentum is $J=aM$, and its horizon quantities are

$$
r_\pm=M\pm\sqrt{M^2-a^2-Q^2},\quad A=4\pi(r_+^2+a^2),\quad \Omega_H=\frac{a}{r_+^2+a^2},\quad \kappa=\frac{r_+-r_-}{2(r_+^2+a^2)},\quad \Phi_H=\frac{Qr_+}{r_+^2+a^2},
$$

the horizon area, angular velocity, surface gravity and electrostatic potential.

**Theorem (Smarr 1973).** For every Kerr–Newman black hole with $M>0$ and $a^2+Q^2\le M^2$,

$$
M=2\Omega_H J+\frac{\kappa A}{4\pi}+\Phi_H Q .
$$

Moreover, these numbers are read off from $g$ and $\mathcal{A}$ as follows.

1. For all real $t,\theta,\phi$, as $r\to\infty$, $g_{tt}=-1+\frac{2M}{r}+O(r^{-2})$ and $g_{t\phi}=-\frac{2J\sin^2\theta}{r}+O(r^{-2})$.
2. On the horizon $r=r_+$, $A=\int_0^\pi\int_0^{2\pi}\sqrt{g_{\theta\theta}\,g_{\phi\phi}}\,d\phi\,d\theta$.
3. For all real $t,\phi$ and $0<\theta<\pi$, as $r$ decreases to $r_+$, $-g_{t\phi}/g_{\phi\phi}\to\Omega_H$ and $\sqrt{\Delta/\Sigma}\;\partial_rN\to\kappa$, where $N=\sqrt{-\left(g_{tt}-g_{t\phi}^2/g_{\phi\phi}\right)}$ is the lapse.
4. For all real $t,\phi$ and $0<\theta<\pi$, at $r=r_+$, $\Phi_H=-(\mathcal{A}_t+\Omega_H\mathcal{A}_\phi)$.

See [Kerr metric in Boyer–Lindquist coordinates](../../physical-cosmology/rotating-black-holes/kerr-metric-boyer-lindquist.md) and [Horizons and extremality of the Kerr metric](../../physical-cosmology/rotating-black-holes/kerr-horizons-and-extremality.md) for the case $Q=0$, and [Surface gravity of a Killing horizon and the zeroth law](../relativistic-fields-and-black-hole-mechanics/killing-horizon-surface-gravity-zeroth-law.md) for surface gravity.

## Remarks

The source's claims beyond the statement above. For stationary, axisymmetric, asymptotically flat vacuum black holes whose event horizon is a Killing horizon of $\partial_t+\Omega_H\partial_\phi$, where $\partial_t$ has norm $-1$ at infinity and the orbits of $\partial_\phi$ have period $2\pi$, with surface gravity $\kappa$ and cross-sections of area $A$, the same formula without the charge term, for the Komar mass and the Komar angular momentum, follows from Komar integrals (Bardeen–Carter–Hawking 1973); it is part 4 of [Komar mass, Komar angular momentum and the Smarr formula](../relativistic-fields-and-black-hole-mechanics/komar-mass-and-angular-momentum.md).

The three terms of the formula are the rotational, the horizon and the electrostatic contribution to the mass.

These remarks are not part of the formal statement.

## Proof sketch

Items 1 to 4 are computed from the formulas for $g$ and $\mathcal{A}$, with $\Delta=0$ at $r=r_+$ and $N^2=\Delta\Sigma/\left((r^2+a^2)^2-\Delta a^2\sin^2\theta\right)$ for $r>r_+$ and $0<\theta<\pi$. The identity follows by inserting the closed forms and using $r_++r_-=2M$ and $r_+r_-=a^2+Q^2$.

For $a^2+Q^2<M^2$ the identity also follows from the first law and Euler homogeneity: $M(\lambda^2A,\lambda^2J,\lambda Q)=\lambda M(A,J,Q)$ for $\lambda>0$ gives $M=2A\,\partial_AM+2J\,\partial_JM+Q\,\partial_QM$, with $\partial_AM=\frac{\kappa}{8\pi}$, $\partial_JM=\Omega_H$, $\partial_QM=\Phi_H$. With $s=A/(4\pi)$ the horizon quantities satisfy $M^2=\frac s4+\frac{Q^2}2+\frac{Q^4+4J^2}{4s}$, and the right side is smooth and positive for $s>0$. So the three derivatives and the identity hold for $a^2+Q^2=M^2$ too, where $\kappa=0$.

In electrovacuum the Komar argument of the vacuum case has the bulk term $d\star d\xi^\flat=2\star\mathrm{Ric}(\xi)$ for the Killing field $\xi=\partial_t+\Omega_H\partial_\phi$. For the Kerr–Newman black hole it produces $\Phi_HQ$. Here $\xi^\flat=g(\xi,\cdot)$, $\mathrm{Ric}(\xi)^a=R^a{}_b\xi^b$, $(\star F)_{ab}=\frac12\epsilon_{abcd}F^{cd}$ for a two-form $F$ and $(\star J)_{abc}=\epsilon_{dabc}J^d$ for a vector $J$.

The proof uses [General first law of black hole mechanics and Wald's Noether-charge entropy](wald-first-law-and-noether-charge-entropy.md) for the derivation from the first law, and [Local stress-energy conservation from the Einstein equation](../../physical-cosmology/general-relativity-foundations/local-conservation-of-stress-energy.md) for the conservation of the current $\mathrm{Ric}(\xi)$ in the Komar argument: the electromagnetic stress–energy tensor is trace-free, so $\mathrm{Ric}(\xi)^a=8\pi T^a{}_b\xi^b$, and $\xi$ is a Killing field.

## Sources

- L. Smarr, Mass formula for Kerr black holes, Physical Review Letters 30 (1973), 71–73, doi:10.1103/PhysRevLett.30.71.
- J. M. Bardeen, B. Carter and S. W. Hawking, The four laws of black hole mechanics, Communications in Mathematical Physics 31 (1973), 161–170, doi:10.1007/BF01645742.
