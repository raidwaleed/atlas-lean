# Regular functions as ratios of line sections

Let $Y$ be a noetherian scheme, $L$ an invertible sheaf, $d>0$ and $s\in\Gamma(Y,L^d)$. Let $Y_s$ be the open where $s$ spans the fibre. For $S=S(Y,L)$ the ratio map

$$S_{(s)}=(S[1/s])_0\xrightarrow{\sim}\Gamma(Y_s,\mathcal O_Y),\qquad a/s^k\longmapsto a|_{Y_s}/s^k,$$

is an isomorphism, compatible with further restriction to $Y_{st}$ for any positive-degree homogeneous $t$. No ampleness or non-zero-divisor condition on $s$ is needed.

## Depends on

- [Schemes and their affine charts](../../schemes-and-morphisms/schemes-affine-schemes-and-stalks/schemes-and-their-affine-charts/statement.md)
- [Line bundle](../../schemes-and-morphisms/projective-varieties-and-ample-line-systems/line-bundle.md)
- For an invertible sheaf $L$ on $Y$, write $S(Y,L)=\bigoplus_{j\ge0}\Gamma(Y,L^j)$, with tensor powers and multiplication of sections.
- [The basic open of a section](../../../Geometry/ringed-spaces/ringed-spaces-and-their-sections/basic-open-of-a-section.md), applied in local frames.
- [Equal-degree fractions](../../../RingTheory/ideals-and-constructions/localization-of-rings-and-modules/localization-away-from-an-element-and-prime-avoi/homogeneous-localization/equal-degree-fractions.md)

## Proof depends on

- [Representatives with a power of the denominator](../../../RingTheory/ideals-and-constructions/localization-of-rings-and-modules/localization-away-from-an-element-and-prime-avoi/homogeneous-localization/powers-of-a-homogeneous-denominator.md)
- [Passing to a product denominator](../../../RingTheory/ideals-and-constructions/localization-of-rings-and-modules/localization-away-from-an-element-and-prime-avoi/homogeneous-localization/map-away-from-a-product.md)
- A principal open in an affine scheme is affine with ring the localization away from the defining function (Mathlib, `AlgebraicGeometry.IsAffineOpen.isLocalization_basicOpen` for the ring).
- Open subsets of a noetherian space are quasi-compact (Mathlib, `TopologicalSpace.noetherianSpace_iff_isCompact`): finite unions of members of any open cover have a maximal member, which must cover.

## Expansion

Check the grading convention for the application. Clear denominators on finitely many affine trivializations. Local numerators may disagree on overlaps away from $Y_s$; multiply by one more common power of $s$ before gluing. Treat the kernel by the same uniform annihilation argument.

## Sources

- K.-W. Lan, *Integral models of toroidal compactifications with projective cone decompositions*, IMRN 2017, for the application to the Hodge section ring. The argument here is for schemes.
