# Matching orbital integrals on norm-one slices

Let $A=\mathbb R_{>0}$ under multiplication. Write two locally compact Hausdorff groups as $A\times H_F$ and $A\times H_E$, with a continuous automorphism $\sigma$ on the latter acting trivially on $A$ and preserving $H_E$. Think of $H_F,H_E$ as the norm-one subgroups. Suppose that regularity depends only on the second coordinate and that the norm relation on regular classes satisfies

$$
(a,y)\longleftrightarrow(b,x)\quad\text{if and only if}\quad b=a^\ell\ \text{and}\ y\longleftrightarrow x,
$$

where $\ell\ge1$ is an integer and $y\longleftrightarrow x$ relates a twisted class in $H_E$ to an ordinary class in $H_F$. Use the same quotient measures after identifying each centralizer quotient with the one in the second factor. Assume the orbital integrals exist.

Let $f,\phi$ on the first and second groups have matching ordinary and twisted orbital integrals on corresponding regular classes, with the ordinary integral zero off norms. Write $f_b(x)=f(b,x)$ and $\phi_a(y)=\phi(a,y)$. Then for each $a>0$, $f_{a^\ell}$ and $\phi_a$ have matching orbital integrals on the norm-one subgroups, including vanishing off norms. Hence any identity $L_F(g)=L_E(h)$ valid for all matching norm-one tests gives

$$
L_F(f_{a^\ell})=L_E(\phi_a)
$$

whenever the slices are in the test spaces.

## Depends on

- [Topological group](../../../../Topology/topological-groups/topological-group.md)
- [Hausdorff space](../../../../Topology/general-topology/hausdorff-separation/hausdorff-space.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Haar measure](../../../../MeasureTheory/haar-measure/is-haar-measure.md)
- [Integration over quotients of locally compact groups](../../../../MeasureTheory/haar-measure/integration-over-quotients-of-locally-compact-groups.md), for quotient measure conventions.
- [Orbital integrals, stable orbital integrals, and Shalika germ expansion](../../trace-formula-shimura-and-global-langlands/orbital-integrals-and-shalika-germs.md), for the ordinary orbital integral.
- [Twisted orbital integrals on GLₙ](twisted-orbital-integrals-on-gl-n.md), for the twisted conjugation formula at non-archimedean places.
- [The norm map on GLₙ for a cyclic extension](norm-map-on-gl-n-for-a-cyclic-extension.md), for the cyclic product convention.

## Proof depends on

No transfer existence theorem is used. The assertion follows from the conjugation formulas and the stated measure convention.

## Expansion

Identify each centralizer with the product of $A$ and the centralizer in the second factor. For the non-norm clause use the same scalar $a^\ell$ as for the matching assertion. In cyclic base change the product of the $\ell$ conjugates of a positive diagonal scalar is its $\ell$-th power.

## Sources

- The statement and argument are derived here.
