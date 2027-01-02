# Real descent of a section lift without increasing its seminorm

Let $X$ be a projective scheme over $\mathbb R$, $Y\subseteq X$ a closed
subscheme and $F$ a coherent sheaf on $X$. Use a subscript $\mathbb C$
for base change to $\mathbb C$. Write $\bar u$ for the section obtained
from $u\in H^0(X_{\mathbb C},F_{\mathbb C})$ by conjugation with respect
to the given real structure. Let $p$ be a seminorm on this complex vector
space such that $p(\bar u)=p(u)$ for all $u$.

If $v\in H^0(Y,F|_Y)$ and $u|_{Y_{\mathbb C}}=v_{\mathbb C}$, then there
is a section $w\in H^0(X,F)$ with

$$
w|_Y=v,\qquad w_{\mathbb C}=\tfrac12(u+\bar u),\qquad
p(w_{\mathbb C})\le p(u).
$$

For a finite sup seminorm over the complex points, invariance holds if
conjugation identifies the fibre seminorm at each point with the one at
its conjugate. No choice of a point fixed by conjugation is required.

## Depends on

- [Coherent module](../../schemes-and-morphisms/derived-categories-of-coherent-sheaves/bounded-coherent/coherent-module.md)
- [Seminorm from subadditivity and scalar homogeneity](../../../Analysis/banach-spaces/normed-spaces/seminorm-from-subadditivity-and-scalar-homogenei/building-a-seminorm-from-a-real-valued-function.md)

## Proof depends on

- [Standard results of coherent cohomology on projective varieties](../../birational-geometry/standard-results-of-coherent-cohomology.md), item 2, for flat base change in degree zero on $X$ and $Y$.
- [The universal property of the tensor product](../../../LinearAlgebra/multilinear-algebra/base-change-and-hom-comparisons-for-tensor-products/tensor-products-and-extension-of-scalars/tensor-products-of-modules/universal-property.md), to apply the real part to the scalar factor.
- [Seminorm from subadditivity and scalar homogeneity](../../../Analysis/banach-spaces/normed-spaces/seminorm-from-subadditivity-and-scalar-homogenei/building-a-seminorm-from-a-real-valued-function.md), for the two seminorm laws in the estimate.

## Expansion

Compare restriction of sections with taking the real part on the complex
scalar factor. Apply the seminorm estimate only after identifying the
complexification of the resulting real section.

## Sources

The descent estimate is derived here from flat base change and the seminorm laws.
