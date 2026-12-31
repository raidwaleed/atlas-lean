# The colon of a chain sum by an ideal from one factor of a tensor product

Let $k$ be a field, $A,B$ commutative unital $k$-algebras and $R=A\otimes_kB$, and write $ER$ for the extension of an ideal $E$ of $A$ along $a\mapsto a\otimes1$ or of $B$ along $b\mapsto1\otimes b$. For an integer $s\ge0$ take chains of ideals $A=P_0\supseteq\cdots\supseteq P_s$ and $B=Q_0\supseteq\cdots\supseteq Q_s$, and an ideal $K$ of $A$, with an arbitrary, possibly infinite, generating set. Then

$$
\left(\sum_{i=0}^s(P_iR)(Q_{s-i}R)\right):_R KR
=\sum_{i=0}^s\big((P_i:_AK)R\big)(Q_{s-i}R).
$$

The same holds with the roles of the two factors exchanged, for an ideal $L$ of $B$.

## Depends on

- [Field](../../../../../Algebra/rings-and-fields/field.md): fields.
- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md): commutative rings with identity.
- [The universal property of the tensor product of modules](../../../../../LinearAlgebra/multilinear-algebra/base-change-and-hom-comparisons-for-tensor-products/tensor-products-and-extension-of-scalars/tensor-products-of-modules/universal-property.md): the tensor product.
- [Extension and contraction of ideals along a ring homomorphism](../../prime-ideals-and-radicals/extension-and-contraction-of-ideals.md): extension of ideals.
- [Sum, intersection and product of two ideals](../../operations-on-ideals/sum-intersection-product-of-ideals.md): sums and products of ideals.
- [Colon of two ideals](../../operations-on-ideals/colon-ideal.md): the colon of two ideals.

## Proof depends on

- [Extending a linearly independent set within a larger set](../../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/existence-of-bases/exists-linear-indep-on-extension.md): extending a linearly independent set inside a larger set, for a basis of $B$ adapted to the chain $Q_0\supseteq\cdots\supseteq Q_s$.
- [A product basis for the tensor product of free modules](../../../../../LinearAlgebra/multilinear-algebra/base-change-and-hom-comparisons-for-tensor-products/tensor-products-and-extension-of-scalars/tensor-products-of-modules/basis.md): the products of basis vectors of $A$ and $B$ form a basis of $A\otimes_kB$, so every element of $R$ is uniquely $\sum_\beta x_\beta\otimes b_\beta$ with $x_\beta\in A$.
- [Testing a generating set suffices for the colon of a submodule](../../colon-ideals-and-ideal-quotients/testing-a-generating-set.md): the colon by an ideal is the colon by any generating set of it, here the elements $\kappa\otimes1$, $\kappa\in K$, of $KR$.
- [How the colon changes under inclusion](../../colon-ideals-and-ideal-quotients/changing-the-two-arguments.md): colons by a fixed set are monotone in the first argument, so $(P_i:_AK)$ is again a descending chain starting at $A$.
- Multiplication in $R$ on pure tensors, $(a\otimes b)(a'\otimes b')=aa'\otimes bb'$, and the two factor maps (Mathlib, `Algebra.TensorProduct.tmul_mul_tmul`, `Algebra.TensorProduct.includeLeft_apply`, `Algebra.TensorProduct.includeRight_apply`).
- The product of two ideals, restricted to a $k$-submodule, is the product of the restricted submodules (Mathlib, `Ideal.restrictScalars_mul`), and a product of submodules is spanned over $k$ by the products of their elements (Mathlib, `Submodule.mul_eq_span_mul_set`), the extension of an ideal spanned by a set is spanned by its image (Mathlib, `Ideal.map_span`), and pure tensors are additive and $k$-linear in each factor (Mathlib, `TensorProduct.add_tmul`, `TensorProduct.tmul_add`, `TensorProduct.smul_tmul'`).
- Base change of a basis: the $1\otimes b_\beta$ form an $A$-basis of $A\otimes_kB$ (Mathlib, `Algebra.TensorProduct.basis`, `Algebra.TensorProduct.basis_apply`).
- [Interchanging the two factors of a tensor product](../../../../../LinearAlgebra/multilinear-algebra/base-change-and-hom-comparisons-for-tensor-products/tensor-products-and-extension-of-scalars/tensor-products-of-modules/symmetry.md): interchanging the two factors, for the version with an ideal of $B$; the swap is an isomorphism of $k$-algebras (Mathlib, `Algebra.TensorProduct.comm`), so it carries extended ideals, products, sums and colons to the corresponding ones.
- The colon of the whole ring is the whole ring (Mathlib, `Submodule.top_colon`), so the chain $(P_i:_AK)$ starts at $A$.

## Expansion

- Formalize the statement, derived here.

## Sources

- Derived here.
