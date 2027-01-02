# A colon formula for two chains of ideals in a tensor product

Let $k$ be a field and $A,B$ commutative unital $k$-algebras. In $R=A\otimes_k B$ multiplication satisfies $(a\otimes b)(a'\otimes b')=aa'\otimes bb'$. For an ideal $E$ of either algebra, write $ER$ for its extension along $a\mapsto a\otimes 1$ or $b\mapsto 1\otimes b$, respectively. For ideals $U,V$ of a ring $C$, put $(U:_C V)=\{x\in C:xV\subseteq U\}$.

Take ideals $K$ of $A$ and $L$ of $B$. For an integer $s\ge 0$, let

$$
A=P_0\supseteq P_1\supseteq\cdots\supseteq P_s,
\qquad B=Q_0\supseteq Q_1\supseteq\cdots\supseteq Q_s
$$

be chains of ideals. Taking the colon by the product of the two extended ideals gives

$$
\left(\sum_{i=0}^s(P_iR)(Q_{s-i}R)\right):_R\big((KR)(LR)\big)
=\sum_{i=0}^s\big((P_i:_A K)R\big)\big((Q_{s-i}:_B L)R\big).
$$

The colons on the right are taken before extension. At $s=0$ both sides are the unit ideal of $R$.

## Depends on

- [Field](../../../../../Algebra/rings-and-fields/field.md)
- [Commutative ring with identity](../../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [The universal property of the tensor product of modules](../../../../../LinearAlgebra/multilinear-algebra/base-change-and-hom-comparisons-for-tensor-products/tensor-products-and-extension-of-scalars/tensor-products-of-modules/universal-property.md)
- [Ideal of a ring](../../ideal.md)
- [Extension of ideals along a ring homomorphism](../../prime-ideals-and-radicals/extension-and-contraction-of-ideals.md)
- [Sum, intersection and product of two ideals](../../operations-on-ideals/sum-intersection-product-of-ideals.md)
- [Colon of two ideals](../../operations-on-ideals/colon-ideal.md)

## Proof depends on

- [The colon by a product of two ideals is a successive colon](../../colon-ideals-and-ideal-quotients/colon-by-a-product-of-two-ideals.md): the colon by $(KR)(LR)$ is the colon by $KR$ followed by the colon by $LR$.
- [The colon of a chain sum by an ideal from one factor of a tensor product](colon-of-a-chain-sum-by-a-one-factor-ideal.md): the colon of a chain sum by $KR$, and by symmetry by $LR$, replaces the chain of that factor by its colons.
- [How the colon changes under inclusion](../../colon-ideals-and-ideal-quotients/changing-the-two-arguments.md): $(P_i:_AK)$ and $(Q_j:_BL)$ are again descending chains starting at $A$ and $B$.
- Swapping the factors is an isomorphism of $k$-algebras (Mathlib, `Algebra.TensorProduct.comm`), for the second application of the one-factor colon, and $(A:_AK)=A$, $(B:_BL)=B$ (Mathlib, `Submodule.top_colon`), so the intermediate chains start at the whole rings.

## Expansion

- Formalize the statement, derived here.

## Sources

- The colon formula is derived here. For the tensor multiplication, factor maps, extension and colon conventions: the mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, `Algebra.TensorProduct.tmul_mul_tmul`, `Algebra.TensorProduct.includeLeft_apply`, `Algebra.TensorProduct.includeRight_apply`, `Ideal.map` and `Submodule.colon`.
