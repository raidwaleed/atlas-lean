# Encoding cyclic resultants in the integral group ring

Let $f,g$ be nonzero complex polynomials and let $G$ be a subgroup of $\mathbb C^\times$ containing their leading coefficients and all their nonzero roots. For either polynomial $h$, let $a$ denote its leading coefficient, $\ell$ the multiplicity of zero, and $u_1,\ldots,u_d$ its nonzero roots with repetitions. Put

$$
D(h)=(-1)^{\ell+d}[a]\prod_{i=1}^d(1-[u_i])\quad\text{in }\mathbb Z[G].
$$

Then $r_m(f)=r_m(g)$ for every positive integer $m$ if and only if $D(f)=D(g)$. This equivalence allows roots of unity and empty nonzero root lists.

## Depends on

- [The cyclic resultant sequence of a polynomial](cyclic-sequence.md)
- For an abelian group $G$, the integral group ring $\mathbb Z[G]$ consists of finite integer linear combinations of independent symbols $[u]$, with $[u][v]=[uv]$ and $[1_G]=1$.
- [Root multiplicity](../../../../zeros-of-polynomials/subspace-polynomials-over-finite-fields/root-multiplicity.md).

## Proof depends on

- [Reading cyclic resultants from the roots](root-product.md)
- [How a zero root changes every cyclic resultant](zero-roots.md)
- [Vandermonde determinant](../../../../zeros-of-polynomials/l1-norm-and-root-bounds-for-polynomials/graph-products-of-root-distances/vandermonde-determinant.md).
- Sending $[u]$ to $u^m$ and extending by integer linearity preserves multiplication. A square complex matrix with nonzero determinant has zero kernel.

## Expansion

Check the argument order of the resultant against the source. Apply the first $s$ positive power evaluations to the difference on a support of size $s$. The starting index one introduces a nonzero factor in each Vandermonde column.

## Sources

- Christopher J. Hillar, *Cyclic Resultants*, arXiv:math/0401220v3 (not read; unverified), for the matching problem. The formulation and argument here use finite sums in the integral group ring.
