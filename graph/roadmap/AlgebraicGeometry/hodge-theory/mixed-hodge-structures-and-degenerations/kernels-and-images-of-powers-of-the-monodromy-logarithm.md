# Kernels and images of powers of the monodromy logarithm

Let $T$ be a linear operator on a rational vector space $V$, and put $A=T-I$. Assume $A^b=0$ for some integer $b\ge 1$. Set

$$
N=\sum_{i=1}^{b-1}(-1)^{i+1}A^i/i.
$$

Then for every integer $r\ge 0$ one has

$$
\ker N^r=\ker A^r,\qquad N^rV=A^rV.
$$

Thus the identity of $V$ identifies the two quotient spaces by these images. The equalities require no finite-dimensionality assumption.

## Depends on

- [Linear map](../../../Algebra/modules/linear-map.md)
- [Truncated rational logarithm](../limiting-hodge-structures/truncated-rational-log.md)
- [Kernel of a linear map](../../../Algebra/modules/kernel-linear-map.md)
- [Range of a linear map](../../../Algebra/modules/range-linear-map.md)
- [Quotient module](../../../Algebra/modules/quotient-module.md)

## Proof depends on

- [Invertibility of one plus a locally nilpotent operator](../../../LinearAlgebra/linear-maps-and-duality/cyclic-locally-nilpotent/is-unit-one-add-of-forall-exists-pow-app.md)

## Expansion

Write $N=A(I+C)$ where $C$ is a polynomial in $A$ with no constant term. Include $b=1$ by taking $C=0$ in that case. Use the invertible factor on opposite sides of $A^r$ to compare kernels and images.

## Sources

- The statement and argument are derived here.
