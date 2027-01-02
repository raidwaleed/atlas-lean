# Pressure balance of a zonal flow

In a [planar incompressible shearing sheet](planar-shearing-sheet.md) let $\Omega>0$ be the rotation rate and $S=q\Omega$ the shear rate, with $q$ real. Let $V,P:\mathbb R\to\mathbb R$ be of class $C^1$. The steady fields

$$
u=0,\qquad v=-Sx+V(x),\qquad p=P(x)
$$

describe a zonal flow: the velocity is along $y$ and depends only on the radial coordinate $x$. Here $V$ is its offset from the background shear. These fields solve the sheet equations if and only if

$$
V(x)=\frac{P'(x)}{2\Omega}\qquad(x\in\mathbb R).
$$

So the flow runs ahead of the background shear where the pressure increases outward and lags behind it where the pressure decreases outward.

## Depends on

- [Planar incompressible shearing sheet](planar-shearing-sheet.md)

## Proof depends on

- [Off the equator, geostrophic balance determines the velocity](../../../geophysical-fluid-dynamics/geostrophic-balance/geostrophic-velocity.md), for the Coriolis parameter $2\Omega$ and unit density

## Expansion

Source check: look for a published statement of this equivalence for the planar incompressible sheet, or prove it in Lean. The last two works cited below give related balances in other models.

## Related topics

- [Absolute vorticity of a zonal flow in pressure balance](absolute-vorticity-of-a-zonal-flow.md): the vorticity of the same flow, in terms of the pressure.

## Sources

The main result is derived here. The first credit is for the pressure convention only. The other two are background, for related balances in other models.

- [H. N. Latter and J. Papaloizou, *Local models of astrophysical discs*, arXiv:1708.09285v1 (2017; MNRAS acceptance recorded on the listing, read 2026-12-21), §3.3, (35)–(36), p. 5, pressure convention; $q_R=-q$, $q_Z=0$][latterPapaloizou2017localv1].
- [A. Johansen, A. Youdin and H. Klahr, *Zonal flows and long-lived axisymmetric pressure bumps in magnetorotational turbulence*, The Astrophysical Journal 697 (2009), 1269–1289; numbering of arXiv:0811.3937v2, for a magnetized gas under Keplerian shear: §4, (12), p. 9, an approximate balance, and §5, (15), p. 11, the balance of one Fourier mode in a simplified model without the radial Lorentz force][johansenYoudinKlahr2009zonalv2].
- [O. M. Umurhan, *Potential vorticity dynamics in the framework of disk shallow-water theory: I. The Rossby wave instability*, Astronomy & Astrophysics (2010), doi:10.1051/0004-6361/201015210; numbering of arXiv:1008.2073v1, §2, (1), p. 2, the leading-order balance in a model of a thin disk layer, with the midplane enthalpy in place of the pressure][umurhan2010potentialv1].

[latterPapaloizou2017localv1]: https://arxiv.org/abs/1708.09285v1
[johansenYoudinKlahr2009zonalv2]: https://arxiv.org/abs/0811.3937v2
[umurhan2010potentialv1]: https://arxiv.org/abs/1008.2073v1
