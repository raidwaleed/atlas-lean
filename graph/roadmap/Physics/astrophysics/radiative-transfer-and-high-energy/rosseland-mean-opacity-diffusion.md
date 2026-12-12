# Rosseland mean opacity radiative diffusion

Deep inside an optically thick medium in local thermodynamic equilibrium whose Planck function varies slowly through second order in optical depth, radiation diffuses: the specific intensity is the Planck function plus a small anisotropic correction proportional to the temperature gradient. Summing over frequency, the radiative flux obeys a diffusion law whose effective opacity is the Rosseland mean, a harmonic mean weighted by the temperature derivative of the Planck function.

Setting: static medium with density $\rho$ and temperature $T(z)$ in plane-parallel geometry; frequency-dependent absorption coefficient $\kappa_\nu>0$ per unit mass, with $0<\int_0^\infty\kappa_\nu^{-1}\,\partial_TB_\nu\,d\nu<\infty$ at each level considered; local thermodynamic equilibrium with Planck function $B_\nu(T)$; transfer equation $\mu\,\partial_z I_\nu = \kappa_\nu\rho\,(B_\nu - I_\nu)$; $\sigma$ is the Stefan–Boltzmann constant.

Slow variation, with a small parameter $0<\epsilon<1$: let $\tau_\nu$ be the optical depth, $d\tau_\nu=\kappa_\nu\rho\,dz$, and let $g_\nu\ge B_\nu$ be integrable in $\nu$. The parameter $\epsilon$ stands for the ratio of the photon mean free path $(\kappa_\nu\rho)^{-1}$ to the temperature scale height, uniformly in $\nu$. Precisely, assume $|\partial_{\tau_\nu}B_\nu|\le\epsilon g_\nu$ and $|\partial_{\tau_\nu}^2B_\nu|\le\epsilon^2g_\nu$ throughout the medium for every $\nu$, and consider only levels $z$ whose optical distance from each boundary is at least $2\ln(1/\epsilon)$ for every $\nu$, the radiation entering at a boundary being at most $g_\nu$. A small gradient alone is not enough: for unit mean free path and $T=1+\epsilon\cos z$ the correction at $z=0$ is of order $\epsilon$, although $dT/dz=0$ there.

**Theorem (Rosseland 1924).** At such levels, to first order in $\epsilon$,

$$
I_\nu(z,\mu) = B_\nu(T) - \frac{\mu}{\kappa_\nu\rho}\frac{\partial B_\nu}{\partial T}\frac{dT}{dz} + O(\epsilon^2),
$$

where the error is at most a constant times $\epsilon^2g_\nu$, and the total flux, up to an error $O(\epsilon^2)$, is

$$
F = -\frac{16\sigma T^3}{3\kappa_R\rho}\frac{dT}{dz}, \qquad \frac{1}{\kappa_R} = \frac{\int_0^\infty \kappa_\nu^{-1}\,\partial_T B_\nu\,d\nu}{\int_0^\infty \partial_T B_\nu\,d\nu}, \qquad \int_0^\infty \partial_T B_\nu\,d\nu = \frac{4\sigma T^3}{\pi}.
$$

The Rosseland mean is the unique frequency-independent opacity for which the gray diffusion law reproduces the exact first-order flux for every temperature gradient.

## Depends on

None.

## Proof depends on

None.

## Expansion

1. Nondimensionalize the transfer equation with the mean free path and scale height and set up the Chapman–Enskog-type expansion $I_\nu = I_\nu^{(0)} + \epsilon I_\nu^{(1)} + \cdots$.
2. Solve order by order: $I_\nu^{(0)} = B_\nu$ and $I_\nu^{(1)}$ proportional to $\mu\,\partial_z B_\nu$. Bound the remainder from the solution along rays, $I_\nu=\int_0^\infty e^{-s/|\mu|}B_\nu\,ds/|\mu|$ up to the boundary terms, by a second-order Taylor expansion of $B_\nu$ in optical depth.
3. Compute the monochromatic flux to first order: $F_\nu = 2\pi\int_{-1}^1 I_\nu\mu\,d\mu = -\frac{4\pi}{3\kappa_\nu\rho}\partial_z B_\nu + O(\epsilon^2g_\nu)$.
4. Integrate over frequency and evaluate $\int \partial_T B_\nu\,d\nu$ from the Stefan–Boltzmann law.
5. Prove the uniqueness characterization and the harmonic–arithmetic mean inequality $\kappa_R \le \int_0^\infty \kappa_\nu\,\partial_T B_\nu\,d\nu \big/ \int_0^\infty \partial_T B_\nu\,d\nu$ (same weight; the comparison with the Planck mean can fail in either direction).

## Sources

- S. Rosseland, "Note on the absorption of radiation within a star", Monthly Notices of the Royal Astronomical Society 84 (1924), 525–528, doi:10.1093/mnras/84.7.525. Definition of the mean opacity for radiative diffusion.
- G. B. Rybicki and A. P. Lightman, Radiative Processes in Astrophysics, Wiley, New York, 1979, ISBN 0-471-82759-2. Chapter 1, radiative diffusion and the Rosseland approximation.
