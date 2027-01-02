# Order parameter of the driven Kuramoto flow on the Lorentzian Ott–Antonsen manifold

Let $K,\Lambda,\Omega,\omega_0$ be real, let

$$
g(\omega)=\frac1{\pi\,(1+(\omega-\omega_0)^2)},
$$

and let $\alpha_0$ be an [admissible](admissible.md) amplitude. Let $(f_t)_{t\ge0}$, with order parameter $\eta$, be the [driven continuum Kuramoto flow](driven-continuum-kuramoto-flow.md) from the state $p_{\alpha_0(\omega)}(\theta)\,d\theta\,g(\omega)\,d\omega$, where $p_\alpha$ is the [Poisson density](poisson-density.md). Then $\eta(0)=\overline{\alpha_0(\omega_0-i)}$, and $\eta$ solves the [order-parameter equation](order-field.md)

$$
\eta'=-\tfrac12\bigl(\overline F\,\eta^2-F\bigr)-\bigl(1+i(\Omega-\omega_0)\bigr)\eta,\qquad F=K\eta+\Lambda,
$$

on $[0,\infty)$. In particular, if $\Lambda=0$ and $\Omega=\omega_0$, then at every time with $\eta\ne0$ the modulus $\rho=|\eta|$ satisfies

$$
\rho'=-\Bigl(1-\frac K2\Bigr)\rho-\frac K2\,\rho^3,
$$

and the phase $\eta/|\eta|$ has derivative $0$.

## Remarks

The source's claims beyond the statement above. In the model without a drive the source starts from the density $\Delta/(\pi(\Delta^2+(\omega-\omega_0)^2))$ with any half-width $\Delta>0$. It then shifts the phase and rescales the frequency, so that the centre is $0$ and the half-width is $1$ without loss of generality (Section III, just before Eq. (10)).

## Depends on

- [Driven continuum Kuramoto flow](driven-continuum-kuramoto-flow.md)
- [Admissible amplitudes](admissible.md)
- [Poisson density](poisson-density.md)
- [Order field](order-field.md)

## Proof depends on

- [The Lorentzian ansatz manifold is invariant and closes on the order parameter](exists-order-parameter-invariant.md)
- [The phase flow carries Ott–Antonsen densities to Ott–Antonsen densities](phase-flow-carries-ott-antonsen-densities.md)
- [Well-posedness of the driven continuum Kuramoto flow](well-posedness-of-the-driven-continuum-kuramoto-flow.md)
- [Density and order-parameter moment](poisson-density-moments.md)
- [The Kuramoto reduction](has-deriv-at-norm-order.md)

## Related results

- [Synchronization threshold on the Lorentzian Ott–Antonsen manifold](../coupled-oscillators/kuramoto-lorentzian-onset.md), for the long-time behavior without a drive

## Expansion

The statement and its proof are derived here; no further steps need pages.

The solution of the order-parameter equation and its family of amplitudes give a driven flow from the same state. By uniqueness it is the given one.

## Sources

- E. Ott and T. M. Antonsen, Low dimensional behavior of large systems of globally coupled oscillators, Chaos 18 (2008), 037113, <https://arxiv.org/abs/0806.0004>, Sections III and IV.b and Eqs. (10) and (14) (not read; unverified). The passage from the amplitudes to the flow is derived here.
