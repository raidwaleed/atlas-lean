# A nonzero inertia-fixed point forces an inertia image of order two

Let $W$ be a semistable integral Weierstrass model of nonzero discriminant. Assume $W[3]$, the points over $\overline{\mathbb Q}$ killed by $3$, is nonzero with no nonzero proper Galois-stable $\mathbb F_3$-subspace. Let $G_{\mathbb Q}$ be the absolute Galois group of $\mathbb Q$ and $\rho:G_{\mathbb Q}\to\mathrm{GL}_2(\mathbb F_3)$ a continuous surjective homomorphism with mod-three cyclotomic determinant.

Suppose that for each prime $\ell\ne3$ not dividing $\Delta(W)$, at every valuation subring of $\overline{\mathbb Q}$ over $\ell$, each $\sigma\in G_{\mathbb Q}$ preserving the subring and acting by $x\mapsto x^\ell$ on its residue field satisfies

$$\operatorname{tr}(\rho(\sigma))=\ell+1-\#W(\mathbb F_\ell)\quad\text{in }\mathbb F_3,$$

including the point at infinity in the count. Fix a valuation subring $A$ of $\overline{\mathbb Q}$ over $3$, with inertia group $I_A$. If there is a point $x\ne0$ of $W[3]$ such that $\sigma x=x$ for **every** $\sigma\in I_A$, then $|\rho(I_A)|=2$. The fixed point is for the action on the curve; the image size is for the given $\rho$.

## Depends on

- [Semistable integral equations](../frey-curves/is-semistable-model.md)
- [Galois action on torsion](../../torsion-and-galois-representations/galois-action-on-torsion-points/gal-rep.md)
- [Frobenius traces](../../elliptic-curves-over-finite-fields/point-counts-and-frobenius-traces/frobenius-trace.md)
- [Valuation subrings over a prime](../../../../RingTheory/valuation-rings/inertia-and-places-above-a-prime/lies-over-prime.md)
- [Inertia in the absolute Galois group](../../../../RingTheory/valuation-rings/inertia-and-places-above-a-prime/inertia-and-roots-of-unity/inertia-subgroup-in.md)
- [Prime number](../../../../NumberTheory/primes-primality/prime-number.md)
- [Finite field with a prescribed prime power cardinality](../../../../FieldTheory/finite-fields/finite-field-existence.md)
- [Cyclotomic action on roots of unity](../../../../NumberTheory/algebraic-number-theory/galois-representations/cyclotomic-character/ell-adic-cyclotomic-character-spec.md), reduced modulo three.
- [Trace of a square matrix](../../../../LinearAlgebra/linear-maps-and-duality/trace-of-a-linear-map/trace.md)
- [Leibniz formula for the determinant](../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/leibniz-formula/det-apply.md)
- Ellipticity over a field is nonvanishing of the discriminant (Mathlib, `WeierstrassCurve.IsElliptic`).
- [Discrete Galois module of torsion points](../../torsion-and-galois-representations/point-top-rep/galois-torsion.md)

## Proof depends on

- [Frobenius at a prescribed valuation](../../../../RingTheory/valuation-rings/inertia-and-places-above-a-prime/frobenius-exists/exists-is-frobenius-at-of-lies-over-prim.md)
- [A tame-character eigenvector in the supersingular case](../../torsion-and-galois-representations/supersingular-inertia/exists-inertia-mul-vec-eq-tame-character.md), an alternative comparison; the reciprocal argument below avoids a separate reduction-type classification.
- [The sign line at three complementary to a fixed point](the-sign-line-at-three-complementary-to-a-fixed-point.md)
- [Detecting the kernel of a mod-three plane by split primes](detecting-the-kernel-of-a-mod-three-plane-by-split-primes.md)
- [Structure of prime-power torsion](../../isogenies-and-endomorphisms/isogenies-of-elliptic-curves/structure-of-prime-power-torsion.md)
- [The linear action agrees with the action on points](../../torsion-and-galois-representations/galois-action-on-torsion-points/gal-linear-map-apply.md)
- [Open stabilizers of points](../../torsion-and-galois-representations/is-open-stabilizer.md)
- [Good model at a valuation subring](../../torsion-and-galois-representations/unramified-residual-representations-of-weierstra/is-good-model.md)
- [Residue characteristic above a prime](../../../../RingTheory/valuation-rings/inertia-and-places-above-a-prime/char-p-residue-field-of-lies-over-prime.md)
- [Algebraic closedness of the residue field](../../../../RingTheory/valuation-rings/residue-fields-of-valuation-rings/is-alg-closed-residue-field.md)
- [Algebraicity of the residue field](../../../../RingTheory/valuation-rings/residue-fields-of-valuation-rings/algebra-is-algebraic-zmod-residue-field.md)
- [Ellipticity of the reduced model](../../torsion-and-galois-representations/unramified-residual-representations-of-weierstra/is-elliptic-of-model-map-eq.md)
- [The reduction isomorphism on torsion](../../torsion-and-galois-representations/unramified-residual-representations-of-weierstra/reduce-torsion-equiv.md) and [its value on points](../../torsion-and-galois-representations/unramified-residual-representations-of-weierstra/coe-reduce-torsion-equiv.md).
- [Reduction carries the lift to arithmetic Frobenius](../../reduction-and-integral-models/reduction-of-elliptic-curves/reduce-point-map-of-is-frobenius-at.md)
- [Elements of the finite field are fixed by the field-size power](../../../../FieldTheory/finite-fields/structure-of-finite-fields/every-element-is-a-root-of-x-pow-q-sub-x.md)
- [Polynomial root bound](../../../../Algebra/zeros-of-polynomials/card-roots-le-degree.md)
- [Lagrange’s theorem](../../../../GroupTheory/group-basics/lagrange-theorem.md)
- [Frobenius on roots of unity away from their order](../../../../NumberTheory/algebraic-number-theory/galois-representations/deligne-serre-theorem-on-weight-one-forms/proof-of-the-lambda-adic-representations-of-eigenforms/arithmetic-frobenius-on-roots-of-unity.md)
- [Characteristic polynomial on a plane](../../../../LinearAlgebra/linear-maps-and-duality/similarity-invariants-of-linear-maps/trace-and-determinant/charpoly-of-finrank-eq-two.md)
- [Eigenvalues are the roots of the characteristic polynomial](../../../../LinearAlgebra/eigenvalues-and-canonical-forms/characteristic-polynomials-traces-and-newton-identities/characteristic-polynomials-and-the-cayley-hamilt/characteristic-polynomial/has-eigenvalue-iff-is-root-charpoly.md)

## Expansion

Only the orders of the two inertia images need to agree. At a good prime away from three where a Frobenius lift acts trivially on the curve’s three-torsion, reduction gives nine rational points killed by three. The trace and determinant assumptions then force eigenvalue one for the given representation. Apply the kernel criterion to transfer the image order, without assuming a common choice of basis.

At three work first on the curve itself. The valuation ring in the inertia fixed field has uniformizer three. Use the reciprocal third division polynomial to produce a line on which inertia acts through both signs, complementary to the given fixed point. This proof does not require global irreducibility.

## Sources

- Anthropic, *Fermat's Last Theorem in Lean 4*, [inertia image at three](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Theorems/Thm_WeierstrassCurve_natCard_inertia_map_modThreeRep_eq_two_of_inertia_fixed_torsion.lean#L23-L36), [local cases and comparison](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_WeierstrassCurve_natCard_inertia_map_modThreeRep_eq_two_of_inertia_fixed_torsion.lean#L608-L682), [verification](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/README.md#how-it-was-verified).
- [Action on torsion](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Definitions/Def_FLTPrelim_GaloisRep.lean#L49-L77) and [inertia](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Definitions/Def_FLTPrelim_Ramification.lean#L16-L22).
