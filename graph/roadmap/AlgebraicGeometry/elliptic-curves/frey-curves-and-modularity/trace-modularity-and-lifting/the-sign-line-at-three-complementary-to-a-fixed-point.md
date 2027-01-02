# The sign line at three complementary to a fixed point

Let $W$ be a semistable integral Weierstrass equation of nonzero discriminant. At a valuation subring $A$ of $\overline{\mathbb Q}$ over three, write $I$ for inertia. Suppose $P\in W[3]$ is nonzero and fixed by $I$. There is another point $Q\in W[3]$ such that $(P,Q)$ is a basis and the matrices of $I$ in this basis are exactly

$$\left\{\begin{pmatrix}1&0\\0&1\end{pmatrix},\begin{pmatrix}1&0\\0&-1\end{pmatrix}\right\}.$$

In particular the determinant is injective on the inertia image. No global irreducibility is needed.

## Depends on

- [Semistable integral equations](../frey-curves/is-semistable-model.md)
- [Galois action on torsion](../../torsion-and-galois-representations/galois-action-on-torsion-points/gal-rep.md)
- [Valuation subrings over a prime](../../../../RingTheory/valuation-rings/inertia-and-places-above-a-prime/lies-over-prime.md)
- [Inertia in the absolute Galois group](../../../../RingTheory/valuation-rings/inertia-and-places-above-a-prime/inertia-and-roots-of-unity/inertia-subgroup-in.md)
- [Finite field with a prescribed prime power cardinality](../../../../FieldTheory/finite-fields/finite-field-existence.md)
- [Leibniz formula for the determinant](../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/leibniz-formula/det-apply.md)

## Proof depends on

- [The reciprocal third division polynomial when three is a uniformizer](the-reciprocal-third-division-polynomial-at-a-uniformizer-three.md)
- [The valuation ring in the inertia fixed field is discrete](../../../../RingTheory/valuation-rings/inertia-and-places-above-a-prime/inertia-fixed-field/is-discrete-valuation-ring-comap-fixed-f.md)
- [Three is a uniformizer in this ring](../../../../RingTheory/valuation-rings/inertia-and-places-above-a-prime/inertia-fixed-field/irreducible-nat-cast-comap-fixed-field-i.md)
- [Henselianity of the valuation ring in the inertia fixed field](../../../../RingTheory/valuation-rings/inertia-and-places-above-a-prime/inertia-fixed-field/henselian-local-ring-comap-fixed-field-i.md)
- [Fixed field of a group of automorphisms](../../../../FieldTheory/galois-theory/finite-galois-extensions/galois-correspondence-and-fixed-fields/fixed-field-of-automorphisms.md)
- [Structure of prime-power torsion](../../isogenies-and-endomorphisms/isogenies-of-elliptic-curves/structure-of-prime-power-torsion.md)
- [The linear action agrees with the action on points](../../torsion-and-galois-representations/galois-action-on-torsion-points/gal-linear-map-apply.md)
- [Coordinates of the negative point](../../weierstrass-equations-and-coordinates/negation-of-an-affine-weierstrass-point/the-coordinates-of-the-negative-point.md)
- [Torsion detected by division polynomials](../../../not-yet-classified/smul-some-eq-zero-iff.md), with the third polynomial depending only on the abscissa (Mathlib, `WeierstrassCurve.ψ_three`).

## Expansion

The abscissa of $P$ lies in the inertia fixed field, forcing $b_2$ to be a unit by the reciprocal calculation. The new abscissa is fixed but its two ordinates are not. Inertia therefore acts on their pair by both signs. This line cannot contain $P$.

## Sources

- The statement and argument are derived here.
