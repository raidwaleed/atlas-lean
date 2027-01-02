# One-dimensional diffusive Budyko–Sellers energy-balance model

Let $x=\sin\varphi\in[-1,1]$ be the sine of the latitude $\varphi$. The model has the following data:

- a heat capacity $C>0$, a meridional heat diffusivity $D>0$, a global-mean insolation $Q>0$, and coefficients $A,B>0$ of the outgoing longwave flux $A+BT$;
- an insolation distribution $s:[-1,1]\to(0,\infty)$ that is continuous and even and satisfies $\int_0^1s(x)\,dx=1$;
- an ice-edge temperature $T_{\mathrm{ice}}\in\mathbb R$;
- a coalbedo $a(x,T)\in(0,1]$, that is, one minus the albedo, for $x\in[-1,1]$ and $T\in\mathbb R$. Either $T\mapsto a(x,T)$ is infinitely differentiable for every $x$, or there are constants $a_f>a_i$ such that $a(x,T)=a_f$ for $T>T_{\mathrm{ice}}$ and $a(x,T)=a_i$ for $T<T_{\mathrm{ice}}$, for every $x$. In the second case the value at $T=T_{\mathrm{ice}}$ is any number in $(0,1]$ and may depend on $x$.

A temperature $T(x,t)$, a real number for $x\in[-1,1]$ and $t>0$, is called a solution of the one-dimensional diffusive Budyko–Sellers energy-balance model when the following holds at every time $t>0$. For every $x\in(-1,1)$ the derivatives $\partial_tT$, $\partial_xT$ and $\partial_x\big((1-x^2)\partial_xT\big)$ exist at $(x,t)$ and

$$
C\,\frac{\partial T}{\partial t} = \frac{\partial}{\partial x}\!\left(D(1 - x^2)\frac{\partial T}{\partial x}\right) + Q\,s(x)\,a(x, T) - (A + B\,T),
$$

and there is no heat flux at the poles:

$$
\lim_{x\downarrow-1}(1-x^2)\,\partial_xT(x,t)=0,\qquad\lim_{x\uparrow1}(1-x^2)\,\partial_xT(x,t)=0.
$$

See [Ice line of a temperature profile in sine latitude](ice-line-of-a-temperature-profile.md) for the definition of an ice line of a temperature profile.

## Remarks

- The model generalizes global energy balance to latitude by adding spherical meridional heat diffusion across sine-latitude $x=\sin\varphi\in[-1,1]$.
- Here $T(x,t)$ is the zonal-mean surface temperature. The diffusion coefficient $D(1-x^2)$ vanishes at the poles, so the equation is a degenerate parabolic one on $(-1,1)\times(0,\infty)$.
- Since $s$ is even, $\frac12\int_{-1}^1s(x)\,dx=1$, so $Q$ is the mean of $Q\,s$ over the sphere.
- The equator $x=0$ is an interior point and carries no boundary condition. If at some time $t>0$ a solution is symmetric between the hemispheres, $T(-x,t)=T(x,t)$ for all $x\in[-1,1]$, then $\partial_xT(0,t)=0$, because an even function that is differentiable at $0$ has derivative $0$ there. For such a solution on the half $0<x<1$ this is the boundary condition at the equator.
- With the step coalbedo, a solution that does not depend on time has no ice line: at an ice line $x_s$ the equation would make $\partial_x\big((1-x^2)\partial_xT\big)$ jump, and a derivative that exists everywhere has no jump.
- For the step coalbedo, steady states with an ice line are therefore understood in a wider sense. Such a steady state is a hemispherically symmetric temperature $T(x)$, $T(-x)=T(x)$, that is continuous on $[-1,1]$ and continuously differentiable on $(-1,1)$. It satisfies the equation with $\partial T/\partial t=0$ at every $x\in(-1,1)$ with $x\ne\pm x_s$, and it satisfies the condition of no heat flux at the poles. Its ice-line latitude $x_s\in(0,1)$ is characterized by $T(x_s)=T_{\mathrm{ice}}$ with $T(x)>T_{\mathrm{ice}}$ for $|x|<x_s$ and $T(x)<T_{\mathrm{ice}}$ for $|x|>x_s$. The page [Cahalan–North slope-stability theorem for diffusive energy-balance models](cahalan-north-slope-stability-theorem.md) uses this notion: continuous steady profiles whose heat flux is continuous at the ice edge, with the balance required away from the two ice-edge crossings $x=\pm x_s$.

This is not part of the definition.

## Sources

- G. R. North, *Theory of energy-balance climate models*, J. Atmos. Sci. 32(11) (1975), 2033–2043, [DOI:10.1175/1520-0469(1975)032<2033:TOEBCM>2.0.CO;2](https://doi.org/10.1175/1520-0469(1975)032<2033:TOEBCM>2.0.CO;2).
- G. R. North and K.-Y. Kim, *Energy Balance Climate Models*, Wiley-VCH (2017), Sections 5.5 and 7.1, [DOI:10.1002/9783527698844](https://doi.org/10.1002/9783527698844).

## Related topics

- [Zero-dimensional Budyko–Sellers energy-balance model](zero-dimensional-budyko-sellers-model.md): the balance for the global mean temperature, without heat transport.
