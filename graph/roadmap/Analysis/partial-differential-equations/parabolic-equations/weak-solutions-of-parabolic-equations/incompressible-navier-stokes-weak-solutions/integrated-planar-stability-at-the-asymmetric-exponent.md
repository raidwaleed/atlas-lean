# Integrated planar stability at the asymmetric exponent

Let $U\subseteq\mathbb R^2$ be a bounded open set with Lipschitz boundary
and let $T,\nu>0$. Write $H$ and $V$ for the closures of smooth compactly
supported divergence-free fields in $L^2(U;\mathbb R^2)$ and
$H^1_0(U;\mathbb R^2)$, respectively. Give $H$ the $L^2$ norm, $V$ the
gradient norm $\|v\|_V=\|\nabla v\|_2$ and its continuous real dual $V'$
the corresponding dual norm.

For $i=1,2$, let $u_i$ be a no-slip Leray–Hopf solution on $[0,T]$ with
viscosity $\nu$, initial velocity in $H$ and force $f_i\in L^2(0,T;V')$.
The initial velocities and forces may differ. Put $w=u_1-u_2$ and
$g=f_1-f_2$. For the weakly continuous representatives and every
$0\le s\le t\le T$,

$$
\begin{aligned}
&\|w(t)\|_H^2+\frac{\nu}{2}\int_s^t\|w(r)\|_V^2\,dr\\
&\qquad\le\left(\|w(s)\|_H^2+\frac{2}{\nu}\int_s^t\|g(r)\|_{V'}^2\,dr\right)
\exp\left(\frac{1}{2\nu}\int_s^t\|u_2(r)\|_V^2\,dr\right).
\end{aligned}
$$

Only the second velocity enters the exponential. The norms in $V$ and
$V'$ inside the integrals are evaluated almost everywhere.

## Depends on

- [Bounded Lipschitz domain](../../../elliptic-equations/regularity-of-domain-boundaries/is-bounded-lipschitz-domain.md)
- [Divergence-free Sobolev spaces](divergence-free-sobolev-spaces-and-helmholtz-projection.md)
- [Leray–Hopf weak solutions](leray-hopf-weak-solution-of-navier-stokes.md)

## Proof depends on

- [Time integrability of convection and a two-solution energy identity](time-integrability-of-convection-and-a-two-solution-energy-identity.md)
- [The no-slip Navier–Stokes trilinear form in two dimensions](no-slip-trilinear-form.md)
- Young's inequality $2ab\le\varepsilon a^2+b^2/\varepsilon$ for real $a,b$ and $\varepsilon>0$.
- [Generalized Gronwall inequality](../../../../ordinary-differential-equations/existence-and-uniqueness-of-solutions/picard-iteration/generalized-gronwall-inequality.md)

## Expansion

Track the dissipation used by convection and forcing separately. Retain the
integrated dissipation in the scalar quantity estimated from time $s$.

## Sources

- [Leray–Hopf weak solutions](leray-hopf-weak-solution-of-navier-stokes.md) and [divergence-free spaces](divergence-free-sobolev-spaces-and-helmholtz-projection.md), for the weak equation and norm conventions only. The estimate for differing initial data and forces is derived here.
