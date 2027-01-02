# Recovering the subgrade modulus from interior deflection

Let $E,h,k,P>0$ and $-1<\nu<1/2$. Model a homogeneous isotropic pavement slab as an infinite classical thin plate in static equilibrium. Here $E$ is Young’s modulus, $h$ the uniform thickness, $\nu$ Poisson’s ratio and $k$ the constant of proportionality between downward deflection and upward reaction per unit area. A single downward point load has magnitude $P$.

Assume the two scalar inputs for the [radius of relative stiffness](pavement-radius-of-relative-stiffness.md) $\ell$ and the [deflection](interior-point-load-on-a-pavement-slab.md) $z_i$ at the load, with zero contact radius:

$$
\ell=\sqrt{\sqrt{\frac{Eh^3}{12(1-\nu^2)k}}},\qquad
z_i=\frac{P}{8k\ell^2}.
$$

Then $z_i>0$, and the subgrade modulus is recovered by

$$
k=\frac{12(1-\nu^2)}{Eh^3}\left(\frac{P}{8z_i}\right)^2.
$$

The input is the model value for zero contact radius, not an arbitrary measured deflection.

## Proof sketch

Put $D=Eh^3/(12(1-\nu^2))$, which is positive. Then $\ell$ is the positive fourth root of $D/k$, and [Inverting the scalar point-load law](invert-the-point-load-law.md) for the rigidity $D$ gives both assertions.

## Related results

- [A point load on an infinite plate with local elastic support](infinite-plate-under-a-point-load.md): for rigidity $D=Eh^3/(12(1-\nu^2))$, this addresses the centre value under an explicit equation on the plane. The scalar inversion above takes that value as an input.

## Remarks

The infinite-plane equation alone gives no finite-slab error bound.

## Sources

- H. M. Westergaard, *Stresses in concrete pavements computed by theoretical analysis*, Public Roads 7 (April 1926), no. 2, pp. 25–35, p. 25, equation (1) and Case II, and p. 33, equations (14), (17) and (18).
- Positivity and the displayed inverse are derived here from the two assumed inputs.
