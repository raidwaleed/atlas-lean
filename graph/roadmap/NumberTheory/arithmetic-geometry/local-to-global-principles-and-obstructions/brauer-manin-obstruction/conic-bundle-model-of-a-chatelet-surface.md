# Conic bundle model of a Châtelet surface

Let $k$ be a field of characteristic different from $2$ with algebraic closure $\overline k$, let $a\in k^\times$, and let $F\in k[u,v]$ be a nonzero binary form of even degree $2d\ge2$ that is separable: no square of a linear form over $\overline k$ divides it. Consider the closed subschemes

$$
X_0\subset\mathbb P^2_k\times\mathbb A^1_k:\quad y^2-az^2=F(t,1)\,w^2,
\qquad
X_\infty\subset\mathbb P^2_k\times\mathbb A^1_k:\quad y^2-az^2=F(1,s)\,w^2,
$$

where $[y:z:w]$ are the coordinates on $\mathbb P^2_k$, and $t$ and $s$ are the coordinates on the two affine lines. Glue them over $t\ne0$ and $s\ne0$ by

$$
s=t^{-1},\qquad [y:z:w]\longmapsto[y:z:t^dw].
$$

The result $X$ is a smooth, projective and geometrically integral surface over $k$. The two projections glue to a morphism $\pi\colon X\to\mathbb P^1_k$, where $t=u/v$, with the following fibres.

- Over a geometric point where $F$ does not vanish, the fibre is a smooth conic.
- Over a zero $x\in\mathbb P^1(\overline k)$ of $F$, the fibre is the union of two distinct lines $\ell_{x,\alpha}$ given by $y=\alpha z$, one for each square root $\alpha\in\overline k$ of $a$. They meet in one point, $y=z=0$.

The zeros of $F$ and the square roots of $a$ lie in the separable closure of $k$ in $\overline k$, and each $\sigma\in\operatorname{Gal}(\overline k/k)$ maps $\ell_{x,\alpha}$ to $\ell_{\sigma x,\sigma\alpha}$.

**Châtelet surfaces.** Let $K$ be a number field, $a\in K^\times$ a nonsquare and $P\in K[t]$ separable of degree $3$ or $4$. Then $F(u,v)=v^4P(u/v)$ is a separable form of degree $4$. The open subscheme $v\ne0$, $w\ne0$ of the resulting $X$ is the affine surface $y^2-az^2=P(t)$, so $X$ is a smooth projective Châtelet surface for $(a,P)$. The zeros of $F$ are the four elements of the set $D$ consisting of the roots of $P$ in $\overline K$, together with $\infty=[1:0]$ if $\deg P=3$.

## Depends on

- [Châtelet surfaces over a number field](chatelet-surface.md)
- [Projective space over a field](../../../../AlgebraicGeometry/schemes-and-morphisms/projective-schemes-and-adic-thickenings/projective-space/projective-space.md) and [projectivity over a field](../../../../AlgebraicGeometry/schemes-and-morphisms/projective-schemes-and-adic-thickenings/projective-space/is-projective.md)
- [Smooth morphisms of schemes](../../../../AlgebraicGeometry/schemes-and-morphisms/etale-smooth-and-unramified-morphisms/smooth-morphisms/smooth-morphism-of-schemes.md)

## Proof depends on

- [Jacobian criterion for smoothness over a field](../../../../RingTheory/algebras-and-differentials/kahler-differentials-and-derivations/differentials-and-infinitesimal-lifting/jacobian-criterion-over-a-field.md)
- [Stalks of a smooth scheme over a regular ring are domains](../../../../AlgebraicGeometry/schemes-and-morphisms/etale-smooth-and-unramified-morphisms/smooth-morphisms/is-domain-stalk-of-smooth.md) and [connected components that are irreducible components](../../../../AlgebraicGeometry/schemes-and-morphisms/etale-smooth-and-unramified-morphisms/smooth-morphisms/connected-component-eq-irreducible-compo.md), for integrality
- [Smooth schemes over a field are reduced](../../../../AlgebraicGeometry/schemes-and-morphisms/etale-smooth-and-unramified-morphisms/smooth-morphisms/is-reduced-of-smooth-over-field.md)

## Sources

This is the standard conic bundle model of these surfaces. It is credited to the following papers, which are cited for Châtelet surfaces without a locator for the model.

- Jean-Louis Colliot-Thélène, Jean-Jacques Sansuc, and Peter Swinnerton-Dyer, *Intersections of two quadrics and Châtelet surfaces, I*, Journal für die reine und angewandte Mathematik 373 (1987), 37–107, <https://doi.org/10.1515/crll.1987.373.37> (not read; unverified).
- Jean-Louis Colliot-Thélène, Jean-Jacques Sansuc, and Peter Swinnerton-Dyer, *Intersections of two quadrics and Châtelet surfaces, II*, Journal für die reine und angewandte Mathematik 374 (1987), 72–168, <https://doi.org/10.1515/crll.1987.374.72> (not read; unverified).
