# The tautological bundle over the infinite Grassmannian is locally trivial

Use the frame spaces $V_k=V_r(\mathbb C^{r+k})$, the span maps $q_k\colon V_k\to G_k=\operatorname{Gr}_r(\mathbb C^{r+k})$, the finite tautological total spaces $E_k=\{(L,v):L\in G_k,\ v\in L\}\subseteq G_k\times\mathbb C^{r+k}$, the direct limits $V_r(\mathbb C^\infty)$ and $E=\varinjlim_kE_k$, the orbit space $BU(r)=V_r(\mathbb C^\infty)/U(r)$ and the projection $p\colon E\to BU(r)$, $(L,v)\mapsto L$, of the [tautological complex bundle in the Grassmannian model](tautological-complex-bundle.md).

1. The coordinate inclusions $\mathbb C^{r+k}\subseteq\mathbb C^{r+k+1}$ induce continuous injective maps $V_k\to V_{k+1}$, $G_k\to G_{k+1}$ and $E_k\to E_{k+1}$ that commute with the span maps and the projections, and $p$ is continuous.
2. A subset $W$ of $BU(r)$ is open if and only if $W\cap G_k$ is open in $G_k$ for every $k$; so $BU(r)$ is the [direct limit](../../../general-topology/direct-limits-of-topological-spaces/space.md) of the spaces $G_k$.
3. Let $L_0\in BU(r)$ with an orthonormal basis $f_1,\dots,f_r$, and let $U_{L_0}$ be the set of the $L\in BU(r)$ on which the orthogonal projection onto $L_0$ is injective. Then $U_{L_0}$ is open, and

$$
\Phi(L,v)=\bigl(L,(\langle v,f_1\rangle,\dots,\langle v,f_r\rangle)\bigr)
$$

is a homeomorphism from $p^{-1}(U_{L_0})$ onto $U_{L_0}\times\mathbb C^r$, with the product topology, that is complex-linear on each fibre. Here the standard inner product $\langle v,w\rangle=\sum_iv_i\overline{w_i}$ is linear in its first argument, so $v\mapsto\langle v,f_j\rangle$ is complex-linear. So $\gamma_r$ is locally trivial with fibre $\mathbb C^r$ over the open cover by the sets $U_{L_0}$, which contain their points $L_0$.

## Depends on

- [The tautological complex bundle in the Grassmannian model](tautological-complex-bundle.md)
- [Direct limit of topological spaces](../../../general-topology/direct-limits-of-topological-spaces/space.md)

## Proof depends on

- [Quotient topology](../../../topological-spaces/lattice-of-topologies-and-induced-topologies/quotient-topology.md), for maps out of the spaces $G_k$
- [Subspace topology](../../../topological-spaces/lattice-of-topologies-and-induced-topologies/subspace-topology.md), for the spaces $E_k$
- [Prod Map right](../../../not-yet-classified/quotient-product/prod-map-right.md), the product of a quotient map with the identity of the locally compact space $\mathbb C^r$

## Expansion

- Source check: compare with the local trivializations of the tautological bundle in the notes of Mitchell cited below, §7.

## Sources

- Stephen A. Mitchell, [*Notes on principal bundles and classifying spaces*](https://sites.math.washington.edu/~mitchell/Notes/prin.pdf), University of Washington, June 2011, §7 (not read; unverified), as background. The statement in this form and its proof are derived here.
