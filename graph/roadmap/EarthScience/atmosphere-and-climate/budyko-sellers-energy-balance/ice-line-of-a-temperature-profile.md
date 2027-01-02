# Ice line of a temperature profile in sine latitude

Let $T_{\mathrm{ice}}\in\mathbb R$ be the ice-edge temperature of a [one-dimensional diffusive Budyko–Sellers model](one-dimensional-diffusive-budyko-sellers-ebm.md), and let $u:[-1,1]\to\mathbb R$ be a temperature profile, a function of the sine $x$ of the latitude. A number $x_s$ is called an ice line of $u$ when $0<x_s<1$, $u(x_s)=T_{\mathrm{ice}}$ and, for all $x\in[-1,1]$,

$$
u(x)>T_{\mathrm{ice}}\ \text{ if }|x|<x_s,\qquad u(x)<T_{\mathrm{ice}}\ \text{ if }|x|>x_s.
$$

## Remarks

- A profile has at most one ice line, since two ice lines $r<x_s$ would give both $u(r)=T_{\mathrm{ice}}$ and $u(r)>T_{\mathrm{ice}}$.
- A profile need not have an ice line: a constant profile has none.
- The profile need not be a solution of the model, and the value $u(-x_s)$ is not prescribed. It equals $T_{\mathrm{ice}}$ when $u$ is even, and also when $u$ is continuous.
- For a temperature $T(x,t)$ that also depends on time, the ice line at time $t$ is the one of the profile $x\mapsto T(x,t)$.

This is not part of the definition.

## Sources

- G. R. North, *Theory of energy-balance climate models*, J. Atmos. Sci. 32(11) (1975), 2033–2043, [DOI:10.1175/1520-0469(1975)032<2033:TOEBCM>2.0.CO;2](https://doi.org/10.1175/1520-0469(1975)032<2033:TOEBCM>2.0.CO;2).
- G. R. North and K.-Y. Kim, *Energy Balance Climate Models*, Wiley-VCH (2017), Sections 5.5 and 7.1, [DOI:10.1002/9783527698844](https://doi.org/10.1002/9783527698844).
