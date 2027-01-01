# Cahalan–North slope-stability theorem for diffusive energy-balance models

For the energy balance of the one-dimensional diffusive Budyko–Sellers model with step ice-albedo feedback and a temperature that falls from the equator to the pole, the sign of the slope $dQ/dx_s$ along a smooth branch of symmetric steady states determines linear stability to symmetric perturbations. The steady states satisfy the balance away from the ice line.

Take the data of the [one-dimensional diffusive Budyko–Sellers model](one-dimensional-diffusive-budyko-sellers-ebm.md) with the step coalbedo, $0<a_i<a_f\le1$, and with $s$ smooth, and let $Q>0$ vary. A solution of the model that does not depend on time has no ice line, because the coalbedo jumps there. A wider notion is therefore used on this page: a *steady state* with ice line $x_s\in(0,1)$ is a number $Q>0$ with an even function $T:[-1,1]\to\mathbb R$ such that

- $T$ is continuous on $[-1,1]$ and continuously differentiable on $(-1,1)$, and $x_s$ is the [ice line](ice-line-of-a-temperature-profile.md) of $T$;
- at every $x\in(-1,1)$ with $x\ne\pm x_s$, $\frac{d}{dx}\!\left(D(1-x^2)\frac{dT}{dx}\right)+Q\,s(x)\,a(x)-(A+B\,T)=0$, where $a(x)=a_f$ for $|x| < x_s$ and $a(x)=a_i$ for $|x|>x_s$;
- $(1-x^2)\,T'(x)\to0$ as $x\to\pm1$.

Consider a branch $x_s\mapsto(T_{\mathrm{eq}}(\cdot;x_s),Q(x_s))$ of such steady states over an open interval of ice lines, continuously differentiable for the maximum norm on $[-1,1]$, with $T_{\mathrm{eq}}'(x_s;x_s)<0$. Linearizing about $(T_{\mathrm{eq}},x_s)$ for hemispherically symmetric (even) perturbations $\eta(x)e^{\lambda t}$ yields, on $0 < x < 1$, the Sturm–Liouville eigenvalue problem with a delta-function ice-edge feedback term:

$$
-\frac{d}{dx}\!\left(D(1 - x^2)\frac{d\eta}{dx}\right) + \bigl(B + C\lambda\bigr)\eta - \frac{Q\,s(x_s)(a_f - a_i)}{|T_{\mathrm{eq}}'(x_s)|}\,\delta(x - x_s)\,\eta(x_s) = 0,
$$

with $\eta'(0) = 0$ and $(1 - x^2)\eta'(x) \to 0$ as $x \to 1^-$.

**Real spectrum and at most one unstable mode.** All eigenvalues $\lambda$ of the linearized operator on symmetric perturbations are real, and at most one eigenvalue can be positive.

**Slope-stability criterion.** At any point along the steady-state branch with $Q(x_s) > 0$, the leading eigenvalue $\lambda_0$ vanishes if and only if $Q'(x_s) = 0$; it satisfies $\lambda_0 < 0$ (linearly stable to symmetric perturbations) if and only if $Q'(x_s) > 0$, and $\lambda_0 > 0$ (linearly unstable) if and only if $Q'(x_s) < 0$.

Here $x_s=\sin\varphi_s$, so a larger $x_s$ means an ice line closer to the pole and a smaller ice cap. Near a point of the branch with $Q'(x_s)>0$, where the state is linearly stable, $dx_s/dQ>0$ (warming by a larger $Q$ melts ice and pushes the ice line poleward): the cap shrinks when $Q$ increases along the branch. Derived here: near such a point the mean temperature $\int_0^1T\,dx=\frac1B\big(Q\int_0^1s\,a\,dx-A\big)$ rises with $Q$ along the branch. Near a point with $Q'(x_s)<0$, where the state is linearly unstable, $dx_s/dQ<0$ (warming by a larger $Q$ would require an expanding ice cap): the cap grows when $Q$ increases along the branch.

## Depends on

- [One-dimensional diffusive Budyko–Sellers energy-balance model](one-dimensional-diffusive-budyko-sellers-ebm.md)
- [Ice line of a temperature profile in sine latitude](ice-line-of-a-temperature-profile.md)

## Proof depends on

- [One-dimensional diffusive Budyko–Sellers energy-balance model](one-dimensional-diffusive-budyko-sellers-ebm.md)

## Sources

- R. F. Cahalan and G. R. North, *A stability theorem for energy-balance climate models*, J. Atmos. Sci. 36(7) (1979), 1178–1188, Section 3, [DOI:10.1175/1520-0469(1979)036<1178:ASTFEB>2.0.CO;2](https://doi.org/10.1175/1520-0469(1979)036<1178:ASTFEB>2.0.CO;2).
- G. R. North and K.-Y. Kim, *Energy Balance Climate Models*, Wiley-VCH (2017), Section 7.3, [DOI:10.1002/9783527698844](https://doi.org/10.1002/9783527698844).
