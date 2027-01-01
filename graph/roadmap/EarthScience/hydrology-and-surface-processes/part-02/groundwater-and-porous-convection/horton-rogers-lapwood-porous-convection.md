# Horton–Rogers–Lapwood Porous Convection Threshold

Consider a saturated porous layer $0<z<D$ of infinite horizontal extent under the Darcy–Boussinesq equations. The parameters are the permeability $K>0$, the fluid viscosity $\mu>0$, the reference density $\rho_0>0$, the thermal expansion coefficient $\beta_T>0$, gravity $g>0$ acting in the $-z$ direction, and the effective thermal diffusivity $\kappa_m>0$, defined as the medium conductivity divided by the fluid heat capacity per unit volume. Both boundaries are impermeable and isothermal, at temperature $T_0+\Delta T$ on $z=0$ and $T_0$ on $z=D$, with $D>0$ and $\Delta T>0$. Define

$$\mathrm{Ra}_D=\frac{\rho_0g\beta_T\Delta T\,K\,D}{\mu\,\kappa_m}.$$

Scale lengths by $D$, the temperature perturbation by $\Delta T$, velocity by $\kappa_m/D$ and time so that the coefficient of $\partial_t\theta$ in the equations below is $1$; the layer becomes $0<z<1$. On $\mathbb{R}^3$ with coordinates $(x,y,z)$ let $\Delta$ be the Laplacian and $\Delta_H=\partial_x^2+\partial_y^2$. The normal modes and the periodic perturbations of the conductive state are defined as follows.

**Normal modes.** Let $j\in\mathbb{Z}_{>0}$, let $k,l$ be real with horizontal wavenumber $a=\sqrt{k^2+l^2}>0$, and let $\sigma,W,\Theta$ be complex with $(W,\Theta)\ne(0,0)$. The vertical velocity $w=We$ and the temperature perturbation $\theta=\Theta e$, where $e=\sin(j\pi z)\,e^{i(kx+ly)+\sigma t}$, form a normal mode with growth rate $\sigma$ if they satisfy the linearized equations

$$\Delta w=\mathrm{Ra}_D\,\Delta_H\theta,\qquad \partial_t\theta=w+\Delta\theta$$

for all real $x,y,t$ and all $0<z<1$. The conductive state is called linearly stable if $\operatorname{Re}\sigma\le0$ for every normal mode. For $j\in\mathbb{Z}_{>0}$ and $a>0$ put

$$\sigma_j(a)=\frac{\mathrm{Ra}_D\,a^2}{j^2\pi^2+a^2}-\left(j^2\pi^2+a^2\right).$$

**Periodic perturbations.** For $\ell_0,\ell_1>0$, a periodic perturbation consists of a velocity $u$ with values in $\mathbb{R}^3$ and vertical component $w$, a real pressure $p$ and a real temperature $\theta$. They are $C^2$ functions of $(t,x,y,z)\in\mathbb{R}\times\mathbb{R}^3$, periodic in $x$ with period $\ell_0$ and in $y$ with period $\ell_1$, such that

$$u=-\nabla p+\mathrm{Ra}_D\,\theta\,e_z,\qquad \nabla\cdot u=0,\qquad \partial_t\theta+u\cdot\nabla\theta=w+\Delta\theta$$

for $t>0$ and $0<z<1$, and $w=\theta=0$ on $z=0$ and on $z=1$ for $t\ge0$. Its energy is the integral $E(t)=\int\theta^2\,dx\,dy\,dz$ at time $t$ over the cell $[0,\ell_0)\times[0,\ell_1)\times(0,1)$.

Then the following hold.

1. Every normal mode has growth rate $\sigma=\sigma_j(a)$, and for all $j\in\mathbb{Z}_{>0}$ and all real $k,l$ with $a=\sqrt{k^2+l^2}>0$ there is a normal mode with this growth rate.
2. The principle of exchange of stabilities holds: the growth rate of every normal mode is real.
3. The neutral curve is $\mathrm{Ra}_D=(j^2\pi^2+a^2)^2/a^2$: for $j\in\mathbb{Z}_{>0}$ and $a>0$, this equation holds if and only if $\sigma_j(a)=0$.
4. The conductive state is linearly stable if and only if $\mathrm{Ra}_D\leq4\pi^2$.
5. At the critical value $\mathrm{Ra}_D=4\pi^2$ the marginal mode is $j=1$, $a=\pi$: for $j\in\mathbb{Z}_{>0}$ and $a>0$, $\sigma_j(a)=0$ if and only if $j=1$ and $a=\pi$.
6. If $\mathrm{Ra}_D<4\pi^2$, there is a constant $c>0$ such that, for all $\ell_0,\ell_1>0$ and every periodic perturbation, $E(t)\le e^{-ct}E(0)$ for all $t\ge0$.

See [Darcy's law with intrinsic permeability and hydraulic head](../../../../Physics/fluid-mechanics/porous-media/flow-in-porous-media/darcy-law-with-intrinsic-permeability-and-hydraulic-head.md) for Darcy's law, and [Energy method for the nonlinear stability of a porous layer heated from below](energy-method-for-a-porous-layer-heated-from-below.md) for the result of the energy method as its source reports it.

## Remarks

The source's claims beyond the statement above. The threshold of item 4 holds for wider classes of infinitesimal disturbances than the normal modes. First, item 4 also holds when the disturbances are all horizontally periodic ones, of any periods. Let $w$ and $\theta$ be twice continuously differentiable for $0\le z\le1$ and $t\ge0$, satisfy the linearized equations, be periodic in $x$ and in $y$, and vanish on $z=0$ and $z=1$. In the expansion of $\theta$ in the functions $\sin(j\pi z)\,e^{i(kx+ly)}$ each coefficient is multiplied by $e^{\sigma_j(a)t}$ in time, where $\sigma_j(0)=-j^2\pi^2$. So for $\mathrm{Ra}_D\le4\pi^2$ the $L^2$ norm of $\theta$ over a period cell does not increase, and for $\mathrm{Ra}_D>4\pi^2$ some normal mode, periodic for suitable periods, grows. The same holds for disturbances of finite energy on the whole layer: for $t\ge0$ let $w$ and $\theta$ satisfy the linearized equations, vanish on $z=0$ and $z=1$, and be continuous in time with values in $H^2$ of the layer, $\theta$ also continuously differentiable in time with values in $L^2$. Take the Fourier transform of $\theta$ in $x$ and $y$ and expand it in the functions $\sin(j\pi z)$. For every $t$ and almost every $(k,l)\in\mathbb{R}^2$ each coefficient is again multiplied by $e^{\sigma_j(a)t}$. So for $\mathrm{Ra}_D\le4\pi^2$ the $L^2$ norm of $\theta$ over the layer does not increase, and for $\mathrm{Ra}_D>4\pi^2$ a packet of the modes with $j=1$ and $a$ near $\pi$, where $\sigma_1(a)>0$, is such a disturbance and grows. For any temperature in $L^2$ of the layer at time $0$, multiplying its coefficients by $e^{\sigma_j(a)t}$ gives a disturbance that belongs to the second class from every positive time on, since $\sigma_j(a)\le\mathrm{Ra}_D-(j^2\pi^2+a^2)$. For $\mathrm{Ra}_D\le4\pi^2$ its $L^2$ norm does not increase from time $0$ on. The same threshold holds for solutions $w,\theta$ of the linearized equations that are at each time finite sums of the functions $\sin(j\pi z)\,e^{i(kx+ly)}$, from one finite set of $(j,k,l)$ with any real $k$ and $l$, without a common period. Each coefficient of $\theta$ is again multiplied by $e^{\sigma_j(a)t}$. Here the size of $\theta$ is the mean of $\int_0^1|\theta|^2\,dz$ over the horizontal plane, that is, the limit of its means over squares whose side tends to infinity: for $\mathrm{Ra}_D\le4\pi^2$ this mean does not increase, and for $\mathrm{Ra}_D>4\pi^2$ the mode with $j=1$ and $a=\pi$ grows. For other infinitesimal disturbances no claim is made here. The results for these three classes are derived here; they are not part of the formal statement.

## Proof sketch

The proof uses [Boussinesq nondimensionalization and the Rayleigh number](../../../solid-earth-geophysics/rayleigh-number-of-a-convecting-layer/boussinesq-nondimensionalization-and-the-rayleigh-number.md) for the scales of length, time, velocity and temperature.

## Sources

- C. W. Horton and F. T. Rogers, Convection currents in a porous medium, *Journal of Applied Physics* 16 (1945), no. 6, pp. 367-370, [DOI:10.1063/1.1707601](https://doi.org/10.1063/1.1707601), at the linear stability analysis of a porous layer heated from below, for the critical value $4\pi^2$ (not read; unverified).
- E. R. Lapwood, Convection of a fluid in a porous medium, *Proceedings of the Cambridge Philosophical Society* 44 (1948), no. 4, pp. 508-521, [DOI:10.1017/s030500410002452x](https://doi.org/10.1017/s030500410002452x), at the normal-mode analysis with impermeable isothermal boundaries, for the growth rates, the neutral curve and the critical mode $j=1$, $a=\pi$ (not read; unverified).
- D. A. Nield and A. Bejan, *Convection in Porous Media*, 5th ed., Springer (2017), [DOI:10.1007/978-3-319-49562-0](https://doi.org/10.1007/978-3-319-49562-0), Chapter 6, Internal Natural Convection: Heating from Below, §6.1, the Horton–Rogers–Lapwood problem, for the scaling, the definition of $\mathrm{Ra}_D$ and the linear results (not read; unverified).
- B. Straughan, *The Energy Method, Stability, and Nonlinear Convection*, 2nd ed., Springer (2004), [DOI:10.1007/978-0-387-21740-6](https://doi.org/10.1007/978-0-387-21740-6), §3.4.1, The Darcy equations, p. 56, for the Darcy–Boussinesq equations, and §4.2.1, The Bénard problem for the Darcy equations, pp. 64-69, for the energy method, to which item 6 belongs (not read; unverified).
