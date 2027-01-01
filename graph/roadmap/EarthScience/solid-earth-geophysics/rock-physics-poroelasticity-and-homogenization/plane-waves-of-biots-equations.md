# Plane waves of Biot's equations

Let a homogeneous isotropic porous solid of porosity $\phi\in(0,1)$ and grain density $\rho_s>0$ be saturated by a fluid of density $\rho_f>0$. Let $u$ be the solid displacement and $w=\phi(U-u)$ the relative fluid displacement, where $U$ is the fluid displacement. Let $\rho=(1-\phi)\rho_s+\phi\rho_f$ be the bulk density, $m=\mathcal T\rho_f/\phi$ with tortuosity $\mathcal T\ge1$, $\eta\ge0$ the fluid viscosity and $\kappa>0$ the permeability. With frame bulk modulus $K_{\mathrm{dry}}$, frame shear modulus $\mu>0$, Biot–Willis coefficient $\alpha$ and Biot modulus $M$, put $H=K_{\mathrm{dry}}+\alpha^2M+\tfrac43\mu$ and $C=\alpha M$. Biot's equations (Biot 1956) are

$$\rho\,\ddot u+\rho_f\,\ddot w=(H-\mu)\nabla(\nabla\cdot u)+\mu\nabla^2u+C\nabla(\nabla\cdot w),$$

$$\rho_f\,\ddot u+m\,\ddot w+\frac{\eta}{\kappa}\dot w=C\nabla(\nabla\cdot u)+M\nabla(\nabla\cdot w).$$

Consider a plane wave along the $x$ axis, $u=p\,e^{i(kx-\omega t)}$ and $w=q\,e^{i(kx-\omega t)}$, with $k\in\mathbb{C}$, $\omega\in\mathbb{R}$, $k,\omega\ne0$ and amplitudes $p,q\in\mathbb{C}^3$. It solves Biot's equations if and only if the following two conditions hold.

1. (Shear part) For $j=2$ and $j=3$ the pair $(a_1,a_2)=(p_j,q_j)$ satisfies

    $$\mu k^2a_1=\omega^2(\rho a_1+\rho_fa_2),\qquad 0=\omega^2(\rho_fa_1+ma_2)+\frac{i\omega\eta}{\kappa}\,a_2.$$

2. (Compressional part) The pair $(a_1,a_2)=(p_1,q_1)$ satisfies

    $$k^2(Ha_1+Ca_2)=\omega^2(\rho a_1+\rho_fa_2),\qquad k^2(Ca_1+Ma_2)=\omega^2(\rho_fa_1+ma_2)+\frac{i\omega\eta}{\kappa}\,a_2.$$

The equations of condition 2 have a solution $(a_1,a_2)\ne(0,0)$ if and only if

$$(Hk^2-\rho\omega^2)\Big(Mk^2-m\omega^2-\frac{i\omega\eta}{\kappa}\Big)-(Ck^2-\rho_f\omega^2)^2=0.$$

For $\eta=0$ and real $k$, both systems have real coefficients, and each has a nonzero complex solution if and only if it has a nonzero real one. The statement about plane waves is derived here from Biot's equations.

See [Biot poroelastic waves and the slow P-wave](biot-poroelastic-slow-p-wave-theorem.md) for the speeds of these waves for $\eta=0$ and the dispersion relation for $\eta>0$.

## Depends on

- [Gassmann's poroelastic fluid-substitution theorem](gassmann-poroelastic-fluid-substitution.md), for the Biot–Willis coefficient and the Biot modulus

## Proof depends on

None.

## Expansion

- Source check: compare Biot's equations and the names and signs of their coefficients with the places cited below.

## Sources

- M. A. Biot, Theory of propagation of elastic waves in a fluid-saturated porous solid. I. Low-frequency range, *Journal of the Acoustical Society of America* 28 (1956), pp. 168–178, [DOI:10.1121/1.1908239](https://doi.org/10.1121/1.1908239), credited for Biot's equations, as presented in G. Mavko, T. Mukerji and J. Dvorkin, *The Rock Physics Handbook*, 2nd ed., Cambridge University Press (2009), [DOI:10.1017/CBO9780511626753](https://doi.org/10.1017/CBO9780511626753), §6.1, pp. 266–272 (not read; unverified).
- G. Mavko, T. Mukerji and J. Dvorkin, *The Rock Physics Handbook*, 2nd ed., Cambridge University Press (2009), [DOI:10.1017/CBO9780511626753](https://doi.org/10.1017/CBO9780511626753), §6.1, pp. 266–272, for Biot's equations (not read; unverified).
