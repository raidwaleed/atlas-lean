# Recovering a proper scheme from ample sections

Let $Y$ be proper over an affine noetherian scheme $\operatorname{Spec}B$ and $L$ an ample invertible sheaf on $Y$. For $S=S(Y,L)$ there is a canonical isomorphism over $B$

$$Y\xrightarrow{\sim}\operatorname{Proj}S.$$

There are finitely many sections $s_i$ in one common positive degree such that the $Y_{s_i}$ are affine and cover $Y$, and the corresponding $D_+(s_i)$ cover $\operatorname{Proj}S$. On these charts the map on rings is the ratio map. No generation in degree one is assumed.

## Depends on

- [Line bundle](../../schemes-and-morphisms/projective-varieties-and-ample-line-systems/line-bundle.md)
- [Ampleness of a line bundle](../../schemes-and-morphisms/projective-varieties-and-ample-line-systems/is-ample-line.md)
- For an invertible sheaf $L$ on $Y$, write $S(Y,L)=\bigoplus_{j\ge0}\Gamma(Y,L^j)$, with tensor powers and multiplication of sections.
- [The basic open of a section](../../../Geometry/ringed-spaces/ringed-spaces-and-their-sections/basic-open-of-a-section.md), applied in local frames.
- The projective spectrum of a nonnegatively graded ring has the basic opens $D_+(s)$ for homogeneous $s$ of positive degree, consisting of homogeneous primes not containing $s$ and not containing the whole positive part.

## Proof depends on

- [Regular functions as ratios of line sections](regular-functions-as-ratios-of-line-sections.md)
- [Standard results of coherent cohomology](../../birational-geometry/standard-results-of-coherent-cohomology.md), item 2, for global generation of high twists and Serre vanishing.
- [The reduced closed subscheme on a closed set](../../schemes-and-morphisms/ideal-sheaves-closed-subschemes-and-divisors/reduced-induced-closed-subschemes/is-reduced-subscheme-vanishing-ideal.md), for the ideal of the complement of an affine trivializing open.
- [Global generation](../../algebraic-curves/divisors-line-bundles-and-cohomology-of-curves/curve-vector-bundles/globally-generated.md), used for the twisted ideals of these complements.
- A principal open in an affine scheme is affine with ring the localization away from the defining function (Mathlib, `AlgebraicGeometry.IsAffineOpen.isLocalization_basicOpen` for the ring).
- For homogeneous $s$ of positive degree the standard chart $D_+(s)$ is the spectrum of $S_{(s)}$ (Mathlib, `AlgebraicGeometry.Proj.basicOpenIsoSpec`).
- [Localizing the degree-zero ring a second time](../../../RingTheory/ideals-and-constructions/localization-of-rings-and-modules/localization-away-from-an-element-and-prime-avoi/homogeneous-localization/localizing-a-second-time.md)
- [Gluing morphisms along an open cover](../../schemes-and-morphisms/covers-gluing-and-limits/gluing-morphisms-along-an-open-cover/statement.md)
- [Equality of morphisms into Proj on basic opens](../../schemes-and-morphisms/projective-schemes-and-adic-thickenings/hom-ext-of-forall-exists-basic-open.md), for independence of the chosen cover.

## Expansion

Check the base and the ample bundle in the source application. Twist the ideals of the complements of affine trivializations to obtain sections whose nonvanishing opens lie in those charts. Use vanishing for twists of the kernel of evaluation to show that the radical of the ideal of these sections contains every element of positive degree. Identify the overlaps by degree-zero ratios.

## Sources

- K.-W. Lan, *Integral models of toroidal compactifications with projective cone decompositions*, IMRN 2017, for the application to the Hodge section ring. The argument here is for schemes.
