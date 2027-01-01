# Biot poroelastic waves and the slow P-wave

Let a homogeneous isotropic porous solid of porosity $\phi\in(0,1)$ and grain density $\rho_s>0$ be saturated by a fluid of density $\rho_f>0$. Let $\rho=(1-\phi)\rho_s+\phi\rho_f$ be the bulk density, $m=\mathcal T\rho_f/\phi$ with tortuosity $\mathcal T\ge1$, $\eta\ge0$ the fluid viscosity and $\kappa>0$ the permeability. With frame shear modulus $\mu>0$ and real numbers $K_{\mathrm{dry}},\alpha,M$, which in the model are the frame bulk modulus, the Biot–Willis coefficient and the Biot modulus, put

$$H=K_{\mathrm{dry}}+\alpha^2M+\tfrac43\mu,\qquad C=\alpha M.$$

Assume that the stiffness matrix $A=\begin{pmatrix}H&C\\C&M\end{pmatrix}$ and the inertia matrix $B=\begin{pmatrix}\rho&\rho_f\\\rho_f&m\end{pmatrix}$ are positive definite.

1. (Lossless case $\eta=0$) Let $k,\omega$ be real and nonzero, and take real amplitudes. A shear plane wave is a pair $(a_1,a_2)\ne(0,0)$ with

    $$\mu k^2a_1=\omega^2(\rho a_1+\rho_fa_2),\qquad 0=\omega^2(\rho_fa_1+ma_2);$$

    it exists if and only if $(\omega/k)^2=\mu/(\rho-\rho_f^2/m)$. A compressional plane wave is a vector $a=(a_1,a_2)^{\mathsf T}\ne0$ with $k^2Aa=\omega^2Ba$; it exists if and only if the speed $v=\omega/k$ satisfies

    $$\det(A-v^2B)=(\rho m-\rho_f^2)v^4-(Hm+M\rho-2C\rho_f)v^2+(HM-C^2)=0.$$

    There are real numbers $v_{\mathrm{fast}}\ge v_{\mathrm{slow}}>0$ such that the real roots $v^2$ of this quadratic equation in $v^2$ are exactly $v_{\mathrm{fast}}^2$ and $v_{\mathrm{slow}}^2$. The two speeds are equal if and only if $A$ is a scalar multiple of $B$.

2. (Low-frequency limit with viscous coupling, $\eta>0$) For $\omega>0$ call the following equation for $k^2\in\mathbb{C}$ the dispersion relation of compressional waves:

    $$(Hk^2-\rho\omega^2)\Big(Mk^2-m\omega^2-\frac{i\omega\eta}{\kappa}\Big)-(Ck^2-\rho_f\omega^2)^2=0.$$

    There are complex-valued functions $k_{\mathrm{fast}}^2(\omega)$ and $k_{\mathrm{slow}}^2(\omega)$ such that for every $\omega>0$ the roots of this equation are exactly these two values, and

    $$\frac{\omega^2}{k_{\mathrm{fast}}^2(\omega)}\to\frac H\rho,\qquad \frac{k_{\mathrm{slow}}^2(\omega)}{i\omega}\to\frac1D\qquad\text{as}\quad\omega\to0^+,$$

    with the diffusivity $D=\dfrac{\kappa}{\eta}\cdot\dfrac{HM-C^2}{H}>0$.

See [Plane waves of Biot's equations](plane-waves-of-biots-equations.md) for the wave model behind the equations of items 1 and 2, and [Low-frequency limits of the compressional waves in Biot's theory](low-frequency-limits-of-biot-waves.md) for the speed of the fast wave and the damping of the slow wave. See [Existence and uniqueness for the nonsingular finite Biot rate system](../../hydrology-and-surface-processes/part-02/discretized-biot-consolidation/biot-exists-unique.md) for the discretized equations of consolidation.

## Remarks

The source's claims beyond the statement above. In item 1 the roots $v^2$ are the generalized eigenvalues of the pencil $(A,B)$, that is, the numbers $x$ with $\det(A-xB)=0$, and item 1 says when the two speeds are equal. If they are distinct, there are two compressional speeds, of the fast wave and of the slow wave, beside the one shear speed. For $\eta=0$ and real $\omega\ne0$, the equations of the page on plane waves linked above give both transverse polarizations the shear speed and allow only real wavenumbers, so all these waves travel without loss. Item 1 has the speeds as roots of the determinant equation, the case of equal speeds and the shear speed. The names pencil and generalized eigenvalue, the two polarizations, the fact that only real wavenumbers occur and, with it, the absence of loss are not part of the formal statement; this fact is derived here.

For $\omega<0$ the roots of the dispersion relation of item 2 are the complex conjugates of $k_{\mathrm{fast}}^2(-\omega)$ and $k_{\mathrm{slow}}^2(-\omega)$. With these values as $k_{\mathrm{fast}}^2(\omega)$ and $k_{\mathrm{slow}}^2(\omega)$, both limits of item 2 hold as $\omega\to0$ through nonzero real values. This is derived here; it is not part of the formal statement.

## Proof sketch

The proof uses [Helmholtz P- and S-wave decomposition in elastodynamics](../../../Physics/elasticity-and-structures/linear-elastostatics/helmholtz-p-and-s-wave-decomposition-in-elastodynamics.md) for the separation into shear and compressional waves, and [Gassmann's poroelastic fluid-substitution theorem](gassmann-poroelastic-fluid-substitution.md) for the Biot–Willis coefficient $\alpha$ and the Biot modulus $M$ of the model.

## Sources

- M. A. Biot, Theory of propagation of elastic waves in a fluid-saturated porous solid. I. Low-frequency range, *Journal of the Acoustical Society of America* 28 (1956), pp. 168–178, [DOI:10.1121/1.1908239](https://doi.org/10.1121/1.1908239), credited for items 1 and 2, as presented in G. Mavko, T. Mukerji and J. Dvorkin, *The Rock Physics Handbook*, 2nd ed., Cambridge University Press (2009), [DOI:10.1017/CBO9780511626753](https://doi.org/10.1017/CBO9780511626753), §6.1, pp. 266–272 (not read; unverified).
- M. A. Biot, Theory of propagation of elastic waves in a fluid-saturated porous solid. II. Higher frequency range, *Journal of the Acoustical Society of America* 28 (1956), pp. 179–191, [DOI:10.1121/1.1908241](https://doi.org/10.1121/1.1908241), credited for the high-frequency propagating fast and slow P waves in item 1, as presented in G. Mavko, T. Mukerji and J. Dvorkin, *The Rock Physics Handbook*, 2nd ed., Cambridge University Press (2009), [DOI:10.1017/CBO9780511626753](https://doi.org/10.1017/CBO9780511626753), §6.1, pp. 266–272 (not read; unverified).
- G. Mavko, T. Mukerji and J. Dvorkin, *The Rock Physics Handbook*, 2nd ed., Cambridge University Press (2009), [DOI:10.1017/CBO9780511626753](https://doi.org/10.1017/CBO9780511626753), §6.1, pp. 266–272, for items 1 and 2 (not read; unverified).
