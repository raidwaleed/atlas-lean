# A surjective mod-three representation matching the good traces

Let $W$ be an integral Weierstrass equation with $\Delta(W)\ne0$ and no prime dividing both $\Delta(W)$ and $c_4(W)$. Suppose the points of $W(\overline{\mathbb Q})$ killed by $3$ form a nonzero $\mathbb F_3$-space whose only subspaces stable under $G_{\mathbb Q}=\operatorname{Gal}(\overline{\mathbb Q}/\mathbb Q)$ are zero and the whole space.

There is a continuous surjective homomorphism

$$\rho:G_{\mathbb Q}\longrightarrow\mathrm{GL}_2(\mathbb F_3)$$

for the Krull topology on the source and the discrete topology on the target. Its determinant is the mod-three cyclotomic character (the exponent of the action on cube roots of unity). For every prime $\ell\ne3$ not dividing $\Delta(W)$, every valuation subring $A$ of $\overline{\mathbb Q}$ over $\ell$, and every $\sigma\in G_{\mathbb Q}$ preserving $A$ and acting by $x\mapsto x^\ell$ on its residue field,

$$\operatorname{tr}(\rho(\sigma))=a_\ell(W)\bmod 3,\qquad a_\ell(W)=\ell+1-\#W(\mathbb F_\ell),$$

where the count includes the point at infinity on the reduced equation.

## Depends on

- [Semistable integral equations](../frey-curves/is-semistable-model.md)
- [Galois action on torsion](../../torsion-and-galois-representations/galois-action-on-torsion-points/gal-rep.md)
- [Frobenius traces](../../elliptic-curves-over-finite-fields/point-counts-and-frobenius-traces/frobenius-trace.md)
- [Valuation subrings over a prime](../../../../RingTheory/valuation-rings/inertia-and-places-above-a-prime/lies-over-prime.md)
- Ellipticity over a field is nonvanishing of the Weierstrass discriminant (Mathlib, `WeierstrassCurve.IsElliptic`).
- [Prime number](../../../../NumberTheory/primes-primality/prime-number.md)
- [Finite field with a prescribed prime power cardinality](../../../../FieldTheory/finite-fields/finite-field-existence.md)
- [Cyclotomic action on roots of unity](../../../../NumberTheory/algebraic-number-theory/galois-representations/cyclotomic-character/ell-adic-cyclotomic-character-spec.md), reduced modulo three.
- [Leibniz formula for the determinant](../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/leibniz-formula/det-apply.md)
- [Trace of a square matrix](../../../../LinearAlgebra/linear-maps-and-duality/trace-of-a-linear-map/trace.md)
- [Arithmetic Frobenius at a prescribed place](../../../../RingTheory/valuation-rings/inertia-and-places-above-a-prime/frobenius-exists/exists-is-frobenius-at-of-lies-over-prim.md)
- [Torsion as a discrete Galois module](../../torsion-and-galois-representations/point-top-rep/galois-torsion.md)

## Proof depends on

- [The four abscissas and the determinant on three-torsion](the-four-abscissas-and-the-determinant-on-three-torsion.md)
- [An inertia-fixed point of order three at nodal reduction](an-inertia-fixed-point-of-order-three-at-nodal-reduction.md)
- [Surjectivity from inertia on an irreducible plane modulo three](surjectivity-from-inertia-on-an-irreducible-plane-modulo-three.md)
- [Structure of prime-power torsion](../../isogenies-and-endomorphisms/isogenies-of-elliptic-curves/structure-of-prime-power-torsion.md)
- [The linear Galois action is the action on points](../../torsion-and-galois-representations/galois-action-on-torsion-points/gal-linear-map-apply.md)
- [Open point stabilizers](../../torsion-and-galois-representations/is-open-stabilizer.md)
- [Finite normal extensions and splitting fields](../../../../FieldTheory/galois-theory/finite-galois-extensions/galois-correspondence-and-fixed-fields/finite-normal-extensions-and-splitting-fields.md)
- [Good reduction gives unramified torsion](../../reduction-and-integral-models/good-reduction-torsion-unramified.md) over the [localization at the prime](../../../../RingTheory/valuation-rings/inertia-and-places-above-a-prime/rationals-localized-at-a-prime-as-a-subring-of/localized-at.md), using [rational membership](../../../../RingTheory/valuation-rings/inertia-and-places-above-a-prime/rat-cast-mem-iff-padic-val-rat-nonneg.md).
- [Good model at a valuation subring](../../torsion-and-galois-representations/unramified-residual-representations-of-weierstra/is-good-model.md)
- [Residue characteristic above a rational prime](../../../../RingTheory/valuation-rings/inertia-and-places-above-a-prime/char-p-residue-field-of-lies-over-prime.md)
- [Algebraic closedness of the residue field](../../../../RingTheory/valuation-rings/residue-fields-of-valuation-rings/is-alg-closed-residue-field.md)
- [Algebraicity of the residue field](../../../../RingTheory/valuation-rings/residue-fields-of-valuation-rings/algebra-is-algebraic-zmod-residue-field.md)
- [The reduction isomorphism on torsion](../../torsion-and-galois-representations/unramified-residual-representations-of-weierstra/reduce-torsion-equiv.md) and [its value on points](../../torsion-and-galois-representations/unramified-residual-representations-of-weierstra/coe-reduce-torsion-equiv.md).
- [Reduction carries the lift to arithmetic Frobenius](../../reduction-and-integral-models/reduction-of-elliptic-curves/reduce-point-map-of-is-frobenius-at.md)
- [Arithmetic Frobenius on roots of unity](../../../../NumberTheory/algebraic-number-theory/galois-representations/deligne-serre-theorem-on-weight-one-forms/proof-of-the-lambda-adic-representations-of-eigenforms/arithmetic-frobenius-on-roots-of-unity.md)
- [The quadratic relation for Frobenius](../../elliptic-curves-over-finite-fields/supersingular-elliptic-curves/frobenius-quadratic-relation.md)
- [Cayley–Hamilton for two-by-two matrices](../../../../LinearAlgebra/determinants-and-matrix-identities/commutators-and-small-matrix-identities/mul-self-eq-trace-smul-sub-det-smul-one.md)

## Expansion

Choose a basis of the three-torsion and intersect the open point stabilizers. The four abscissas determine the determinant. Away from three, use good reduction or the simple root at a node to get an inertia-fixed vector, then apply the image criterion. No assumption about inertia at three is needed.

At a good prime $\ell\ne3$, transport the quadratic relation to the torsion plane by reduction. Compare it with Cayley–Hamilton only after identifying the determinant with $\ell$ modulo three. The matrix multiplying the trace difference is invertible, even if it is scalar.

## Sources

- Anthropic, *Fermat's Last Theorem in Lean 4*, [trace and determinant statement](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Theorems/Thm_FLT_LedgerRows_ledg5_no2_hcurve_continuous.lean#L19-L30), [surjectivity and assembly](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_FLT_LedgerRows_ledg5_no2_hcurve_continuous.lean#L274-L331), [verification](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/README.md#how-it-was-verified).
- [Cyclotomic character](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Definitions/Def_GaloisRep_ModThreeCyclotomic.lean#L10-L22), [arithmetic Frobenius](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Definitions/Def_EllipticCurve_FrobeniusTrace.lean#L51-L53) and [irreducibility](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Definitions/Def_FLTPrelim_GaloisRep.lean#L66-L77).
