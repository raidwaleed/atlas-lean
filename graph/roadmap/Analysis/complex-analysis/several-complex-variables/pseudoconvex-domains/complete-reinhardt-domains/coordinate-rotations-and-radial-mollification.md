# Coordinate rotations and radial mollification

Let $U\subseteq\mathbb C^n$ be a Reinhardt domain, $n\ge1$, and let $u:U\to\mathbb R$
be continuous. For $\lambda\in\mathbb C^n$ with $|\lambda_j|=1$ for every $j$, put
$R_\lambda z=(\lambda_jz_j)_{j=1}^n$. Identify $\mathbb C^n$ with Euclidean $\mathbb R^{2n}$.

For $\varepsilon>0$ write $U_\varepsilon=\{z\in U:\operatorname{dist}(z,\partial U)>\varepsilon\}$,
taking $U_\varepsilon=U$ if $U=\mathbb C^n$. With $\eta_\varepsilon$ the rescaled radial
Friedrichs mollifier in real dimension $2n$, put

$$
u_\varepsilon(z)=\int_{|w|<\varepsilon}u(z-w)\eta_\varepsilon(w)\,dw
\qquad (z\in U_\varepsilon).
$$

For each such rotation and each $z\in U_\varepsilon$, the point $R_\lambda z$ belongs to
$U_\varepsilon$ and

$$
(u\circ R_\lambda)_\varepsilon(z)=u_\varepsilon(R_\lambda z).
$$

In particular, if $u$ depends only on the coordinate moduli, so does $u_\varepsilon$.

## Depends on

- [Complete Reinhardt domain](complete-reinhardt-domain.md), for the Reinhardt condition alone.
- [Continuous map between topological spaces](../../../../../Topology/topological-spaces/continuous-map.md)
- [Mollifier domain](../../../../function-spaces/sobolev-spaces-and-variational-foundations/mollifier-domain.md)
- [Mollification](../../../../function-spaces/sobolev-spaces-and-variational-foundations/mollification.md)
- [Standard Friedrichs mollifier on Euclidean space](../../../../function-spaces/sobolev-spaces-and-variational-foundations/standard-mollifier-on-euclidean-space.md), for the radial kernel and its rescalings.

## Proof depends on

- [A multiplicative norm inducing the metric](../../../../normed-groups-and-fields/normed-division-rings/a-multiplicative-norm-inducing-the-metric.md), applied to $\mathbb C$: multiplication by a scalar of modulus one preserves distance, so each coordinate rotation is a real-linear isometry. A [homeomorphism](../../../../../Topology/topological-spaces/homeomorphism.md) carries the boundary of a set to the boundary of its image.
- [Heine–Borel theorem](../../../../../Topology/metric-spaces/heine-borel.md) and [boundedness of continuous maps on a compact space](../../../../../Topology/function-spaces/continuous-functions-on-compact-spaces/continuous-maps-on-a-compact-space-are-bounded.md), for the bound on $u$ on the closed ball about each center.
- [Lebesgue measure of a half-open box](../../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-of-a-half-open-box.md), for a finite upper bound on the volume of the ball.
- [Integrability on a finite-measure set from an almost everywhere bound](../../../../../MeasureTheory/lp-spaces/criteria-for-lp-membership/integrability-on-a-finite-measure-set-from-a-bound.md), for the bounded continuous integrand on the integration ball.
- [The linear part is the derivative](../../../../calculus-in-normed-spaces/frechet-derivatives/derivatives-of-linear-and-affine-maps/the-linear-part-is-the-derivative.md), so the derivative of $R_\lambda$ is $R_\lambda$ at each point.
- [Change of variables on an injective differentiable image](../../../../real-functions/multivariable-calculus/integration-in-several-variables/change-of-variables-on-an-injective-differentiable-image.md), for the linear substitution $w=R_\lambda v$. Applying the formula to the radial kernel of mass one gives absolute Jacobian one.

## Expansion

Separate the action of a surjective isometry on the inner domain from the change of variables in the integral.

## Sources

The commutation identity is derived here.
