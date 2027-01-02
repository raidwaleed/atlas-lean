# Detecting a degree-one basis product by the coproduct

Let $H=\bigoplus_{i\ge0}H^i$ be a graded bialgebra over a field $k$, with $H^0=k\cdot1$, a graded counit and a degree-preserving coproduct $\Delta$ multiplicative for the signed tensor product. Thus $(a\otimes b)(c\otimes d)=(-1)^{\deg b\deg c}ac\otimes bd$ on homogeneous elements. Let $x_1,\ldots,x_r$ be a finite basis of $H^1$ with $r\ge1$.

The component of the iterated coproduct of $x_1\cdots x_r$ in $(H^1)^{\otimes r}$ has coefficient one at $x_1\otimes\cdots\otimes x_r$ in the product basis. In particular $x_1\cdots x_r\ne0$, even in characteristic two. For $r=1$ take the iterated coproduct to be the identity.

## Depends on

- [Every vector space has a basis](../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/existence-of-bases/exists-basis.md)
- The counit identities say that applying the counit to either factor of the coproduct gives the original element, after identifying the scalar tensor factor.

## Proof depends on

- [A product basis for the tensor product](../../../LinearAlgebra/multilinear-algebra/base-change-and-hom-comparisons-for-tensor-products/tensor-products-and-extension-of-scalars/tensor-products-of-modules/basis.md), iterated to distinguish the ordered tensors.

## Expansion

Compare [Elements of degree one are primitive](../../../Algebra/associative-algebras/antipode-of-a-hopf-algebra/unipotence-from-commuting-degree-one-elements/degree-one-is-primitive.md). Only the grading and counit argument is needed here, not its ordinary Hopf algebra multiplication convention. Check the sign convention against the source. A class in degree one is primitive by the two counit identities. Expand the product of the sums putting each class into one slot. The required multidegree forces one class per slot. Only the identity assignment contributes to the specified basis tensor; no division by $r!$ is involved.

## Sources

- G. van der Geer and B. Moonen, *Abelian Varieties*, Chapter VI, for the application to the Picard scheme. The coefficient argument replaces the structure theorem for this bound.
