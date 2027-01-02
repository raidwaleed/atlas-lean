# Differentials in the twisted Hodge–Tate decomposition

Let $K$ be a complete discretely valued field of characteristic zero with perfect residue field of characteristic $p$, $G_K=\operatorname{Gal}(\overline K/K)$ and $C=\widehat{\overline K}$. For a smooth proper geometrically connected curve $X$ over $K$, there is a $K$-linear isomorphism

$$H^0(X,\Omega^1_{X/K})\simeq\bigl(C(1)\otimes_{\mathbb Q_p}H^1_{\mathrm{\acute{e}t}}(X_{\overline K},\mathbb Q_p)\bigr)^{G_K}$$

natural for pullback along dominant $K$-morphisms of such curves. The action on the tensor product is diagonal.

## Depends on

- [The degree-one Hodge–Tate extension of a smooth proper curve](the-degree-one-hodgetate-extension-of-a-smooth-proper-curve.md) for the setting.
- [Cyclotomic character and Tate twists](../../../../NumberTheory/algebraic-number-theory/galois-representations/cyclotomic-character/exists-cyclotomic-character-tate-twists.md)
- [Hodge–Tate representations](../../../../NumberTheory/algebraic-number-theory/galois-representations/fontaine-period-rings/p-adic-hodge-theory/hodge-tate-representations.md)
- [Universal property of the sheaf of relative differentials](../../../../Algebra/categories-of-algebraic-structures/sheaves-of-modules/the-sheaf-of-relative-k-hler-differentials-unive/kaehler-hom-equiv.md)
- [Rational Cohomology](../../../grothendieck-topologies/l-adic-cohomology/ell-adic-cohomology/rational-cohomology.md)
- [The universal property of the tensor product of modules](../../../../LinearAlgebra/multilinear-algebra/base-change-and-hom-comparisons-for-tensor-products/tensor-products-and-extension-of-scalars/tensor-products-of-modules/universal-property.md)

## Proof depends on

- [Unique natural splitting of the two curve weights](unique-natural-splitting-of-the-two-curve-weights.md) with naturality.
- [Tate–Sen theorem on the Galois cohomology of C(i)](../../../../NumberTheory/algebraic-number-theory/galois-representations/fontaine-period-rings/p-adic-hodge-theory/tate-sen-theorem.md): $C(1)^{G_K}=0$ and $C^{G_K}=K$.
- [Every vector space has a basis](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/existence-of-bases/exists-basis.md)
- [A product basis for the tensor product of free modules](../../../../LinearAlgebra/multilinear-algebra/base-change-and-hom-comparisons-for-tensor-products/tensor-products-and-extension-of-scalars/tensor-products-of-modules/basis.md)
- [Tensoring distributes over an indexed direct sum](../../../../LinearAlgebra/multilinear-algebra/base-change-and-hom-comparisons-for-tensor-products/tensor-products-and-extension-of-scalars/tensor-products-of-modules/direct-sums.md): twist each of the two summands.

## Expansion

Twist the Hodge–Tate comparison by one, keeping the underlying $C$-vector spaces and multiplying each action by the cyclotomic character $\chi$. The factors with characters $\chi$ and $\chi^{-1}$ cancel by the pairing of a line with its dual. The right side of the comparison becomes

$$\bigl(C(1)\otimes_K H^1(X,\mathcal O_X)\bigr)\oplus\bigl(C\otimes_K H^0(X,\Omega^1_{X/K})\bigr).$$

In a $K$-basis of either cohomology space, a vector is fixed exactly when each scalar coefficient is fixed. Thus the fixed vectors are exactly $(0,1\otimes\omega)$ with $\omega$ a global differential. Carry this vector back through the twisted comparison. Neither this inclusion nor the comparison uses the bases, and both commute with pullback.

## Sources

- The argument is derived here.
