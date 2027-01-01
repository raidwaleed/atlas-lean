# Lynden-Bell–Pringle self-similar viscous disk spreading theorem

Let a thin axisymmetric disk orbit a point mass $M>0$ with the Keplerian angular velocity $\Omega(R)=\sqrt{GM/R^3}$ at radius $R>0$, where $G>0$ is the gravitational constant. Let $\gamma<2$ and let $R_1,\nu_1,C>0$. Take the kinematic viscosity $\nu(R)=\nu_1(R/R_1)^\gamma$ and put

$$
t_\nu=\frac{R_1^2}{3(2-\gamma)^2\nu_1},\qquad T(t)=1+\frac{t}{t_\nu}.
$$

For $R>0$ and $t>-t_\nu$ define the surface density

$$
\Sigma(R,t)=\frac{C}{3\pi\nu_1(R/R_1)^\gamma}\,T^{-(5/2-\gamma)/(2-\gamma)}\exp\left(-\frac{(R/R_1)^{2-\gamma}}{T}\right)
$$

and the radial velocity

$$
v_R=-\frac{3}{\Sigma R^{1/2}}\frac{\partial}{\partial R}\left(\nu\Sigma R^{1/2}\right).
$$

Then, for all $R>0$ and $t\ge0$,

$$
\frac{\partial\Sigma}{\partial t}=\frac{3}{R}\frac{\partial}{\partial R}\left[R^{1/2}\frac{\partial}{\partial R}\left(\nu\Sigma R^{1/2}\right)\right],
$$

and the following holds.

1. The disk mass $M_d(t)=\int_0^\infty2\pi R\,\Sigma(R,t)\,dR$ is finite and positive for $t\ge0$, and $M_d(t)=M_d(0)\,T^{-1/(2(2-\gamma))}$.

2. The total angular momentum $\int_0^\infty2\pi R^3\,\Omega\,\Sigma(R,t)\,dR$ is finite and has the same value for all $t\ge0$.

3. Let

    $$
    R_t(t)=R_1\left(\frac{T}{2(2-\gamma)}\right)^{1/(2-\gamma)}.
    $$

    For all $t\ge0$ and $R>0$, gas flows inward ($v_R<0$) when $R<R_t(t)$ and outward ($v_R>0$) when $R>R_t(t)$. Moreover $R_t(t)\to\infty$ as $t\to\infty$.

See [Viscous evolution for a fixed rotation law](diffusion-for-a-fixed-rotation-law.md) for the evolution equation of a general rotation law, and [Green function for a spreading viscous ring](spreading-of-a-viscous-ring.md) for a disk that starts as a thin ring.

## Remarks

- The transition radius $R_t$ is strictly increasing in $t$, since $T$ is and the exponent $1/(2-\gamma)$ is positive.
- The disk mass tends to $0$ as $t\to\infty$, since the exponent $-1/(2(2-\gamma))$ is negative. The lost mass is accreted by the central body.
- The angular momentum is carried to arbitrarily large radii by a vanishing fraction of the initial mass, since the part of the disk within any radius $R_0$ has angular momentum at most $\sqrt{GMR_0}\,M_d(t)$, which tends to $0$, while the total is constant and positive.
- Keep the same $\Omega$ and allow any viscosity $\nu(R)$; the following comes from the two [radial flux balances](thin-disk-flux-balances.md). With the [viscous torque](viscous-torque-and-heating.md) $3\pi\sqrt{GM}\,\nu\Sigma R^{1/2}$, the balance of angular momentum gives the mass flux $2\pi R\Sigma v_R$ at each radius at which it holds and $\partial_R(\nu\Sigma R^{1/2})$ exists. Where also $\Sigma>0$, this is the formula for $v_R$. If both balances hold on an open interval of radii, and $\partial_t\Sigma$ and the second derivative of $R\mapsto\nu\Sigma R^{1/2}$ exist there, then the mass balance gives the evolution equation on this interval.

This is not part of the formal statement.

## Sources

- D. Lynden-Bell and J. E. Pringle, The evolution of viscous discs and the origin of the nebular variables, *Monthly Notices of the Royal Astronomical Society* 168 (1974), no. 3, pp. 603-637, [DOI:10.1093/mnras/168.3.603](https://doi.org/10.1093/mnras/168.3.603), credited for the self-similar solution with power-law viscosity, as presented in P. J. Armitage, *Astrophysics of Planet Formation*, 2nd edition, Cambridge University Press (2020), Section 3.2.2 (Solutions to the Disk Evolution Equation), pp. 91-95, [DOI:10.1017/9781108344227](https://doi.org/10.1017/9781108344227) (not read; unverified).

## Related topics

- [Vis-viva equation for a state of negative energy](../../../Physics/classical-mechanics/gravitation-and-orbits/two-body-orbits-vis-viva-impulses-and-the-eccent/vis-viva.md): on a circular orbit of radius $R$ it gives the Keplerian angular velocity $\sqrt{GM/R^3}$.
