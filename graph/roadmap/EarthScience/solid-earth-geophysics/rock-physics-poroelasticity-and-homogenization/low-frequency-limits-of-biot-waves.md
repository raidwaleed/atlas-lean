# Low-frequency limits of the compressional waves in Biot's theory

Take the parameters $\phi,\rho_s,\rho_f,\mathcal T,\eta,\kappa,\mu,K_{\mathrm{dry}},\alpha,M$, the numbers $\rho,m,H,C$ and the positive definite matrices of [Biot poroelastic waves and the slow P-wave](biot-poroelastic-slow-p-wave-theorem.md), with $\eta>0$. For $\omega>0$ let $k_{\mathrm{fast}}^2(\omega)$ and $k_{\mathrm{slow}}^2(\omega)$ be the two roots of the dispersion relation of compressional waves in item 2 of that page, and let $D=\frac{\kappa}{\eta}\cdot\frac{HM-C^2}{H}>0$. For all sufficiently small $\omega>0$ neither root is a real number $\le0$; let $k_{\mathrm{fast}}$ and $k_{\mathrm{slow}}$ be their square roots with positive real part. They are the wavenumbers of the fast wave and of the slow wave $e^{i(kx-\omega t)}$ that travel in the direction of increasing $x$.

1. (Fast wave) As $\omega\to0^+$, the speed $\omega/\operatorname{Re}k_{\mathrm{fast}}$ tends to $\sqrt{H/\rho}$. Let $K_{\mathrm{dry}},\mu,\alpha,M$ be the bulk and shear moduli of the drained frame, the Biot–Willis coefficient and the Biot modulus of [Gassmann's poroelastic fluid-substitution theorem](gassmann-poroelastic-fluid-substitution.md), with the same porosity $\phi$, and let $\rho_s$ and $\rho_f$ be the densities of the mineral grains and of the pore fluid there; that page takes an inviscid fluid, and only the bulk modulus and the density of the fluid enter its formula. Then $\sqrt{H/\rho}$ is Gassmann's saturated P-wave speed $V_P$.
2. (Slow wave) As $\omega\to0^+$, $k_{\mathrm{slow}}^2\sim i\omega/D$, with the real diffusivity $D$, which is proportional to $\kappa/\eta$: the slow wave becomes a diffusion mode. Moreover $\operatorname{Im}k_{\mathrm{slow}}/\operatorname{Re}k_{\mathrm{slow}}\to1$. So the slow wave decays in its direction of travel, and over one wavelength $2\pi/\operatorname{Re}k_{\mathrm{slow}}$ its amplitude is multiplied by a factor that tends to $e^{-2\pi}$.

Items 1 and 2 in this form are derived here.

## Depends on

- [Biot poroelastic waves and the slow P-wave](biot-poroelastic-slow-p-wave-theorem.md), for the parameters and the dispersion relation
- [Gassmann's poroelastic fluid-substitution theorem](gassmann-poroelastic-fluid-substitution.md), for the saturated P-wave speed

## Proof depends on

- [Biot poroelastic waves and the slow P-wave](biot-poroelastic-slow-p-wave-theorem.md), for the limits of the two roots
- [Gassmann's poroelastic fluid-substitution theorem](gassmann-poroelastic-fluid-substitution.md), for the formula for $V_P$

## Expansion

- Source check: compare items 1 and 2 with the low-frequency behaviour of the two compressional waves in the places cited below.

## Sources

- M. A. Biot, Theory of propagation of elastic waves in a fluid-saturated porous solid. I. Low-frequency range, *Journal of the Acoustical Society of America* 28 (1956), pp. 168–178, [DOI:10.1121/1.1908239](https://doi.org/10.1121/1.1908239), credited for the low-frequency behaviour of the fast and the slow wave, as presented in G. Mavko, T. Mukerji and J. Dvorkin, *The Rock Physics Handbook*, 2nd ed., Cambridge University Press (2009), [DOI:10.1017/CBO9780511626753](https://doi.org/10.1017/CBO9780511626753), §6.1, pp. 266–272 (not read; unverified).
- G. Mavko, T. Mukerji and J. Dvorkin, *The Rock Physics Handbook*, 2nd ed., Cambridge University Press (2009), [DOI:10.1017/CBO9780511626753](https://doi.org/10.1017/CBO9780511626753), §6.1, pp. 266–272, for the same results (not read; unverified).
