# Davis–Suppe–Dahlen critical Coulomb wedge

The critical taper of a noncohesive Coulomb wedge is the sum of its surface slope and basal dip when the wedge is everywhere on the verge of failure while it slides over a frictional basal décollement.

Consider a subaerial two-dimensional wedge of homogeneous noncohesive Coulomb material with density $\rho$, internal friction angle $\phi\in(0,\pi/2)$ and pore-fluid pressure ratio $\lambda\in[0,1)$, where $\lambda$ is the pore pressure divided by the lithostatic vertical stress. The upper surface dips at angle $\alpha$ and the base at angle $\beta$, so the taper is $\alpha+\beta$. The base is a décollement with friction coefficient $\mu_b>0$ and pore-pressure ratio $\lambda_b\in[0,1)$. The wedge is critical if it is everywhere at compressive Coulomb failure and on the verge of sliding stably along its base. Assume $\mu_b(1-\lambda_b)<(1-\lambda)\tan\phi$ and $|\tan\alpha|\le(1-\lambda)\tan\phi$; these conditions say that $\phi_b'<\phi$ and $|\alpha'|\le\phi$ for the angles defined next, so that the arcsines below exist. For $\lambda_b=\lambda$ the first condition is $\mu_b<\tan\phi$, so the base is weaker than the wedge; for $\lambda=0$ the second one says that the slope does not exceed the angle of repose $\phi$. Define

$$\alpha'=\arctan\!\left(\frac{\tan\alpha}{1-\lambda}\right),\qquad \phi_b'=\arctan\!\left(\frac{\mu_b(1-\lambda_b)}{1-\lambda}\right),$$

$$\psi_0=\frac12\arcsin\!\left(\frac{\sin\alpha'}{\sin\phi}\right)-\frac{\alpha'}{2},\qquad \psi_b=\frac12\arcsin\!\left(\frac{\sin\phi_b'}{\sin\phi}\right)-\frac{\phi_b'}{2}.$$

The formulas for $\psi_0$ and $\psi_b$ are meant to give the angles that the maximum compressive principal stress makes with the upper surface and with the base of a critical wedge. This page is about the critical tapers $\alpha+\beta$ of the wedge as functions of $\alpha$, the friction and the pore-pressure ratios.

Consider the relation $\alpha+\beta=\psi_b-\psi_0$. If $\alpha$, $\beta$, $\mu_b$ and the resulting angles are small, the relation reduces to

$$\alpha+\beta\approx\frac{\beta+\mu_b(1-\lambda_b)}{1+(1-\lambda)K},\qquad K=\frac{2\sin\phi}{1-\sin\phi}.$$

Here $1+K=(1+\sin\phi)/(1-\sin\phi)$ is the Rankine passive earth-pressure coefficient, the reciprocal of the Rankine active earth-pressure coefficient $(1-\sin\phi)/(1+\sin\phi)$.

For fixed $\alpha$, $\phi$, $\lambda$ and $\mu_b>0$, the value $\psi_b-\psi_0$ strictly decreases as $\lambda_b$ increases within the stated bounds.

Some critical stress fields are linear in depth: for $\alpha=0$, $\lambda=\lambda_b=0$ and $\phi=\pi/6$ the field $(\sigma_{xx},\sigma_{zz},\sigma_{xz})=\rho g\,(3z,z,0)$, with $x$ horizontal and $z$ the depth, is critical for $\mu_b=1/2$ at the basal dips $\arctan(1/3)$ and $\pi/4$.

## Remarks

For $\lambda=\lambda_b=0$ the wedge can be critical at a taper larger than $\psi_b-\psi_0$ as well, because the condition of sliding at the base then fixes only $\sin(2\theta+\phi_b')$ for the angle $\theta$ between the maximum compressive principal stress and the base, and two angles $\theta$ can give the same sine.

On the shallow branch with the basal shear directed as in the example above, where it gives a positive taper, the displayed small-angle form is the approximation of Davis, Suppe and Dahlen for a subaerial wedge. Indeed, the function $x\mapsto\frac12\arcsin(\sin x/\sin\phi)-x/2$, whose values at $\alpha'$ and $\phi_b'$ are $\psi_0$ and $\psi_b$, has derivative $1/K$ at zero, giving $(1-\lambda)K(\alpha+\beta)\simeq\mu_b(1-\lambda_b)-\alpha$. For fixed positive basal friction, increasing the basal pressure ratio lowers this predicted taper. This approximation is not an exact criterion for every branch.

For a wedge driven forward by continued displacement from behind, under boundary conditions that permit rigid sliding along the base, the mechanical interpretation is as follows. Below the critical taper of the shallow branch the wedge deforms internally and thickens until it reaches that taper; slightly above it the wedge slides along its base without internal deformation. This is an idealised picture and not a statement about every stress field or every way of driving. The restriction of the mechanical interpretation cited below to that driving regime and branch is made here; nothing of it is proved here.

For a critical stress field that is linear in depth, as in the example, the stress is uniform up to this increase; not every critical field is of this kind.

## Expansion

- State the exact critical taper. Define on the page the pore pressures in the wedge and on the base, the stress field and the condition of sliding at the base, and give formulas for $\psi_0$ and $\psi_b$ that hold for these definitions: with $\lambda$ and $\lambda_b$ as ratios to the weight of the vertical column above a point, the formulas above are in general not exact when $\lambda_b\ne\lambda$, nor when $\alpha\ne0$ and $\lambda>0$. Name the direction of sliding along the base and the branch $2\theta+\phi_b'\le\pi/2$ for the angle $\theta$ of the remark. Say for which wedges the stress field is unique and linear in depth.
- State the form of this critical taper for small $\alpha$, $\beta$ and $\mu_b$, with the coefficient $K=2\sin\phi/(1-\sin\phi)$, as a limit.
- State how this critical taper changes with the basal pore-pressure ratio $\lambda_b$.

## Depends on

- [Rankine active earth-pressure coefficient](../../hydrology-and-surface-processes/part-02/rankine-earth-pressure/rankine-active-coefficient.md)

## Proof depends on

No proof is written here yet.

## Sources

- D. Davis, J. Suppe and F. A. Dahlen, Mechanics of fold-and-thrust belts and accretionary wedges, *Journal of Geophysical Research* 88(B2) (1983), pp. 1153–1172, [DOI:10.1029/jb088ib02p01153](https://doi.org/10.1029/jb088ib02p01153), section "Theoretical Estimation of Critical Taper", eqs. (17)–(18), p. 1159 (subaerial case $\rho_w=0$, for the small-angle form), and Abstract, p. 1153 (for the effect of the basal pore pressure and for the mechanical interpretation in general).
- F. A. Dahlen, Noncohesive critical Coulomb wedges: an exact solution, *Journal of Geophysical Research* 89(B12) (1984), pp. 10125–10133, [DOI:10.1029/jb089ib12p10125](https://doi.org/10.1029/jb089ib12p10125), credited for the exact critical taper, as presented in F. A. Dahlen, Critical taper model of fold-and-thrust belts and accretionary wedges, *Annual Review of Earth and Planetary Sciences* 18 (1990), pp. 55–99, [DOI:10.1146/annurev.ea.18.050190.000415](https://doi.org/10.1146/annurev.ea.18.050190.000415), eqs. (68)–(78), pp. 76–78 (Dahlen 1984 not read; Dahlen 1990 eqs. (68)–(78), pp. 76–78 read on 2026-12-16).
