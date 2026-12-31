# Ott–Antonsen invariant manifold for globally coupled phase oscillators

Let $K,\Lambda,\Omega$ be real numbers and let $g$ be a probability density on $\mathbb R$, the density of the natural frequencies. For $|\alpha|<1$ let

$$
p_\alpha(\theta)=\frac{1-|\alpha|^2}{2\pi\,|1-\alpha e^{i\theta}|^2}
$$

be the [Poisson density](../ott-antonsen-ansatz-for-the-continuum-kuramoto-m/poisson-density.md) on $\mathbb T=\mathbb R/(2\pi\mathbb Z)$. A function $\alpha$ on the closed lower half-plane is an [admissible](../ott-antonsen-ansatz-for-the-continuum-kuramoto-m/admissible.md) amplitude if

- it is continuous there and holomorphic on the open lower half-plane,
- $|\alpha(w)|\le1$ for every $w$ with $\operatorname{Im}w\le0$, and $|\alpha(\omega)|<1$ for real $\omega$,
- $\alpha(w)\to0$ as $\operatorname{Im}w\to-\infty$, uniformly in $\operatorname{Re}w$.

The **Ott–Antonsen manifold** $M$ is the set of the probability measures

$$
\mu_\alpha=p_{\alpha(\omega)}(\theta)\,d\theta\;g(\omega)\,d\omega
$$

on $\mathbb T\times\mathbb R$ with $\alpha$ admissible.

**Theorem.** Let $\alpha_0$ be admissible, and let $(f_t)_{t\ge0}$, with order parameter $\eta$, be the [driven continuum Kuramoto flow](../ott-antonsen-ansatz-for-the-continuum-kuramoto-m/driven-continuum-kuramoto-flow.md) from $f_0=\mu_{\alpha_0}$. Put $F(t)=K\eta(t)+\Lambda$. Then there is a family of admissible amplitudes $\alpha_t$, $t\ge0$, such that $f_t=\mu_{\alpha_t}$ for every $t\ge0$ and, for every $w$ with $\operatorname{Im}w\le0$, the function $t\mapsto\alpha_t(w)$ solves the [ansatz equation](../ott-antonsen-ansatz-for-the-continuum-kuramoto-m/ansatz-field.md)

$$
\partial_t\alpha_t(w)=-\tfrac12\bigl(F(t)\,\alpha_t(w)^2-\overline{F(t)}\bigr)-i(w-\Omega)\,\alpha_t(w).
$$

Moreover $\overline{\eta(t)}=\int_{\mathbb R}\alpha_t(\omega)g(\omega)\,d\omega$. In particular $M$ is forward invariant under the flow.

For $K>0$ and $\Lambda=\Omega=0$ this concerns the [continuum Kuramoto flow](continuum-kuramoto-flow.md), and the equation reads $\partial_t\alpha+\frac K2(\eta\alpha^2-\overline\eta)+iw\alpha=0$.

## Depends on

- [Driven continuum Kuramoto flow](../ott-antonsen-ansatz-for-the-continuum-kuramoto-m/driven-continuum-kuramoto-flow.md)
- [Admissible amplitudes](../ott-antonsen-ansatz-for-the-continuum-kuramoto-m/admissible.md)
- [Poisson density](../ott-antonsen-ansatz-for-the-continuum-kuramoto-m/poisson-density.md)
- [Ansatz field](../ott-antonsen-ansatz-for-the-continuum-kuramoto-m/ansatz-field.md)

## Proof depends on

- [Well-posedness of the driven continuum Kuramoto flow](../ott-antonsen-ansatz-for-the-continuum-kuramoto-m/well-posedness-of-the-driven-continuum-kuramoto-flow.md)
- [The ansatz equation preserves the admissible amplitudes](../ott-antonsen-ansatz-for-the-continuum-kuramoto-m/ansatz-equation-preserves-admissible-amplitudes.md)
- [The phase flow carries Ott–Antonsen densities to Ott–Antonsen densities](../ott-antonsen-ansatz-for-the-continuum-kuramoto-m/phase-flow-carries-ott-antonsen-densities.md)
- [Density and order-parameter moment](../ott-antonsen-ansatz-for-the-continuum-kuramoto-m/poisson-density-moments.md)

## Related results

- [Order parameter of the driven Kuramoto flow on the Lorentzian Ott–Antonsen manifold](../ott-antonsen-ansatz-for-the-continuum-kuramoto-m/order-parameter-equation-on-the-lorentzian-manifold.md): the closed equation for $\eta$
- [Convergence of the Fourier series of the Ott–Antonsen density](../ott-antonsen-ansatz-for-the-continuum-kuramoto-m/fourier-series-of-the-ott-antonsen-density.md)
- [Distance to the unit circle along the ansatz equation](../ott-antonsen-ansatz-for-the-continuum-kuramoto-m/distance-to-the-unit-circle-along-the-ansatz-equation.md)
- [Dirac limits of the Ott–Antonsen densities](../ott-antonsen-ansatz-for-the-continuum-kuramoto-m/dirac-limits-of-ott-antonsen-densities.md)

## Expansion

The steps have pages, listed under Proof depends on. What is left is to combine them: the order parameter of the flow gives the forcing $F$, the ansatz equation with this forcing gives the amplitudes, and the phase flow carries $\mu_{\alpha_0}$ to $\mu_{\alpha_t}$.

## Sources

- E. Ott and T. M. Antonsen, Low dimensional behavior of large systems of globally coupled oscillators, Chaos 18 (2008), 037113, Section III and Eqs. (6), (8), (9), and Section IV.b for the drive. <https://arxiv.org/abs/0806.0004> (not read; unverified). The bound $|\alpha|\le1$ on the whole closed lower half-plane is part of the definition used here, and it was not compared with the source. The proof for a general density $g$ is derived here.
