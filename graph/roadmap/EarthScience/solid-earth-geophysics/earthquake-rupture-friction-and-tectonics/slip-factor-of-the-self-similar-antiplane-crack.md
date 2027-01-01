# Slip factor of the self-similar antiplane crack and the static crack

Let a homogeneous isotropic elastic whole space have shear modulus $\mu>0$ and S speed $\beta>0$. Let $C$ be the function of item 1 of [Kostrov self-similar shear crack and seismic strain summation](kostrov-self-similar-crack-and-seismic-strain.md): for an antiplane shear crack that occupies $|x|\le vt$ at time $t>0$, grows at constant speed $v\in(0,\beta)$ and has the uniform stress drop $\Delta\tau>0$, the slip of the self-similar solution is $D(x,t)=C(v/\beta)\,\frac{\Delta\tau}{\mu}\sqrt{v^2t^2-x^2}$ for $|x|<vt$.

1. Aki and Richards (2002, §11.1, pp. 539–565) present $C$ as an explicit positive function of $v/\beta$, given by complete elliptic integrals.
2. For $vt=\ell$ fixed and $v\to0$, where $C(v/\beta)\to2$, the slip profile tends to that of the static elliptical crack: the slip across a static antiplane crack $|x|\le\ell$, $\ell>0$, under the uniform stress drop $\Delta\tau$ is $2\,\frac{\Delta\tau}{\mu}\sqrt{\ell^2-x^2}$ for $|x|<\ell$.

In item 2 the static crack is the set $\{y=0,\ |x|\le\ell\}$ in the $(x,y)$ plane. Its displacement $w(x,y)$ is odd in $y$, harmonic for $y>0$, continuous on $y\ge0$ when $w(x,0)$ stands for the limit from $y>0$, and tends to $0$ as $x^2+y^2\to\infty$; it satisfies $w(x,0)=0$ for $|x|\ge\ell$ and $\mu\,\partial_yw(x,y)\to-\Delta\tau$ as $y\to0^+$ for $|x|<\ell$. The slip is $\lim_{y\to0^+}\big(w(x,y)-w(x,-y)\big)$. The slip formula of item 2 is derived here.

## Depends on

- [Kostrov self-similar shear crack and seismic strain summation](kostrov-self-similar-crack-and-seismic-strain.md), for the self-similar solution and the function $C$

## Proof depends on

- [Hopf's boundary-point lemma](../../../Analysis/partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/elliptic-fredholm-regularity-and-maximum-principles/hopf-boundary-point-lemma.md), for the argument at the boundary point, here with a logarithmic barrier on a disc that touches the boundary
- [Strong maximum principle for uniformly elliptic operators](../../../Analysis/partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/elliptic-fredholm-regularity-and-maximum-principles/strong-maximum-principle-for-elliptic-operators.md), for the place of the maximum

## Expansion

- Source check: write out the formula for $C$ from the place cited below, with the modulus of the elliptic integrals, and compare its limit as $v\to0$ with item 2.

## Sources

- B. V. Kostrov, Selfsimilar problems of propagation of shear cracks, *Journal of Applied Mathematics and Mechanics* 28 (1964), pp. 1077–1087, [DOI:10.1016/0021-8928(64)90010-3](https://doi.org/10.1016/0021-8928(64)90010-3), credited for the self-similar shear crack problem, as presented in K. Aki and P. G. Richards, *Quantitative Seismology*, 2nd ed., University Science Books (2002), §11.1, pp. 539–565 (not read; unverified).
- K. Aki and P. G. Richards, *Quantitative Seismology*, 2nd ed., University Science Books (2002), §11.1, pp. 539–565, for item 1 (not read; unverified).
