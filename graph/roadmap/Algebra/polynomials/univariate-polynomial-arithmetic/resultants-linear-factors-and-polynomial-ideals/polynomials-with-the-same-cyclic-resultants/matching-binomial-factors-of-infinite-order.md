# Matching binomial factors of infinite order

Let $G$ be a finitely generated abelian group, $a,b\in G$, and $\epsilon,\delta\in\{1,-1\}$. Suppose the finite lists $u_1,\ldots,u_d$ and $v_1,\ldots,v_e$ consist of elements of infinite order. If

$$
\epsilon[a]\prod_{i=1}^d(1-[u_i])=\delta[b]\prod_{j=1}^e(1-[v_j])
\qquad\text{in }\mathbb Z[G],
$$

then $d=e$ and the lists can be paired so that, after reordering, $u_i=v_i$ outside an index set $J$ and $u_i=v_i^{-1}$ on $J$. For this pairing,

$$
\epsilon(-1)^{|J|}=\delta,\qquad ab^{-1}=\prod_{i\in J}v_i.
$$

Repeated factors are allowed. The group itself may contain torsion.

## Depends on

- For an abelian group $G$, the integral group ring $\mathbb Z[G]$ consists of finite integer linear combinations of independent symbols $[u]$, with $[u][v]=[uv]$ and $[1_G]=1$.
- [Abelian group](../../../../../GroupTheory/group-basics/abelian-group.md).
- [Order of a group element](../../../../../GroupTheory/orders-and-spectra/element-orders/order-of-an-element.md).

## Proof depends on

- [Invariant factor decomposition for finitely generated abelian groups](../../../../../GroupTheory/abelian-groups/structure-of-finitely-generated-abelian-groups/equiv-free-prod-direct-sum-invariant-fac.md).
- Lexicographic order on $\mathbb Z^r$ is total and translation invariant. Adding a strictly positive vector increases a vector strictly.
- A finite nonempty set of degrees in a total order has a least member. Products distribute over finite sums in the group ring.

## Expansion

Check the sign and orientation of the binomials against the source. Use the free projection only to order terms, keeping the full group symbols as basis indices. Orient factors to positive degree, compare the unique lowest terms, and remove matching factors by injectivity on finite supports.

## Sources

- Christopher J. Hillar, *Cyclic Resultants*, arXiv:math/0401220v3 (not read; unverified), for the matching problem. The formulation and argument here use finite sums in the integral group ring.
