# Absolute vorticity of a zonal flow in pressure balance

In a [planar incompressible shearing sheet](planar-shearing-sheet.md) let $\Omega>0$ be the rotation rate and $S=q\Omega$ the shear rate, with $q$ real. Let $V,P:\mathbb R\to\mathbb R$ be of class $C^1$, and suppose that the steady fields

$$
u=0,\qquad v=-Sx+V(x),\qquad p=P(x)
$$

solve the sheet equations. Then $P$ is of class $C^2$, and the absolute vertical vorticity $\zeta=2\Omega+\partial_x v-\partial_y u$ is

$$
\zeta(x)=(2-q)\Omega+\frac{P''(x)}{2\Omega}\qquad(x\in\mathbb R).
$$

The first term is the uniform absolute vorticity of the background shear. The second lowers the vorticity where $P''<0$, as at a nondegenerate maximum of the pressure, and raises it where $P''>0$.

## Depends on

- [Planar incompressible shearing sheet](planar-shearing-sheet.md)
- [Transport of absolute vorticity in the sheet](transport-of-absolute-vorticity.md), for the definition of $\zeta$ only

## Proof depends on

- [Pressure balance of a zonal flow](pressure-balance-of-a-zonal-flow.md)
- [The derivative criterion for one more order on an open set](../../../../Analysis/calculus-in-normed-spaces/smooth-maps/derivative-criterion-on-an-open-set.md), for the second derivative of $P$
- [Derivative of a difference](../../../../Analysis/complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/local-normal-form-of-holomorphic-functions/derivative-of-a-difference.md)
- [Fréchet derivative under a constant scalar action](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/fr-chet-differentiability/constant-action.md)

## Expansion

Source check: look for a published form of the statement for the sheet itself. In the article by Umurhan cited below, which treats a model of a thin disk layer, the numerator of the potential vorticity has the form of $2\zeta$ in units with $\Omega=1$, with the midplane enthalpy in place of $P$.

## Sources

The main result is derived here. The first credit is for conventions only, the second is background.

- [H. N. Latter and J. Papaloizou, *Local models of astrophysical discs*, arXiv:1708.09285v1 (2017; MNRAS acceptance recorded on the listing, read 2026-12-21), §3.3, (35)–(36), p. 5, and §3.4.3, (41), p. 6, pressure and vorticity conventions; $q_R=-q$, $q_Z=0$][latterPapaloizou2017localv1].
- [O. M. Umurhan, *Potential vorticity dynamics in the framework of disk shallow-water theory: I. The Rossby wave instability*, Astronomy & Astrophysics (2010), doi:10.1051/0004-6361/201015210; numbering of arXiv:1008.2073v1, §2, (1), p. 2, and (6), p. 3, the radial balance and the potential vorticity in a model of a thin disk layer, with the midplane enthalpy in place of the pressure][umurhan2010potentialv1].

[latterPapaloizou2017localv1]: https://arxiv.org/abs/1708.09285v1
[umurhan2010potentialv1]: https://arxiv.org/abs/1008.2073v1
