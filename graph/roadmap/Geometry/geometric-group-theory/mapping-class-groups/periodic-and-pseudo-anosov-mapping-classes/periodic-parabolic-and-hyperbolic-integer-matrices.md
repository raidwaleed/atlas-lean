# Periodic, parabolic and hyperbolic matrices of determinant one with integer entries

Let $A\in\mathrm{SL}_2(\mathbb Z)$ and $t=\operatorname{tr}A$. A vector of $\mathbb Z^2$ is *primitive* if its entries are coprime.

1. $A$ has finite order if and only if $|t|<2$ or $A=\pm I$.
2. There is a primitive vector $v\in\mathbb Z^2$ with $Av=v$ or $Av=-v$ if and only if $|t|=2$.
3. If $|t|>2$, then $A$ has two irrational real eigenvalues $\lambda$ and $\lambda^{-1}$ with $|\lambda|>1$. For every nonzero $v\in\mathbb Z^2$ one has $\|A^kv\|\to\infty$ as $k\to\infty$ and as $k\to-\infty$. So $A^kv\ne\pm v$ for all $k\ne0$.

So exactly one of the following holds: $A$ has finite order; $|t|=2$ and $A\ne\pm I$, and then $A$ has infinite order and fixes a primitive vector up to sign; $|t|>2$.

The [mapping class group of the torus](../mapping-class-group-of-torus.md) is isomorphic to $\mathrm{SL}_2(\mathbb Z)$. If one also knows that the isotopy classes of essential simple closed curves on the torus correspond to the primitive vectors up to sign, this is the classification of its mapping classes. For $|t|>2$ the linear map $A$ on $\mathbb R^2/\mathbb Z^2$ represents the class. The lines parallel to its two eigenlines give two transverse foliations of the torus, and $A$ stretches the leaves of the first one by $|\lambda|$ and those of the second one by $|\lambda|^{-1}$.

## Depends on

- [Special linear group over a commutative ring](../../ping-pong-and-free-subgroups/special-linear-group.md), for $\mathrm{SL}_2(\mathbb Z)$
- [Order of an element of a group](../../../../GroupTheory/orders-and-spectra/element-orders/order-of-an-element.md)
- [Trace of a square matrix](../../../../LinearAlgebra/linear-maps-and-duality/trace-of-a-linear-map/trace.md)

## Proof depends on

- [Cayley–Hamilton identity for $2 \times 2$ matrices](../../../../LinearAlgebra/determinants-and-matrix-identities/commutators-and-small-matrix-identities/mul-self-eq-trace-smul-sub-det-smul-one.md)

## Expansion

The statement on matrices and its proof are derived here; no further steps need pages. The remark on the torus needs one more input, the correspondence between the classes of essential simple closed curves and the primitive vectors up to sign, which has no page yet.

## Sources

- B. Farb and D. Margalit, *A Primer on Mapping Class Groups*, Princeton University Press, 2012, in the numbering of the authors' version 5.0, Theorem 13.2 and §§13.1–13.3, pp. 387–398 (not read; unverified), as background, for the trace test.
- The statement in this form and its proof are derived here.
