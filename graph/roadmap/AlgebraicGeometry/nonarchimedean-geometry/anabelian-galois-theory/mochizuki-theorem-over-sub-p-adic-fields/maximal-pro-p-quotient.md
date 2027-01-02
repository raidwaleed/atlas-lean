# Maximal pro-$p$ quotient of a profinite group

Let $D$ be a profinite group and $p$ a prime. Write $\mathcal N_p(D)$ for the open normal subgroups
$N$ of $D$ with $[D:N]=p^a$ for some integer $a\geq 0$. Put

$$
R_p(D)=\bigcap_{N\in\mathcal N_p(D)}N,\qquad D^{(p)}=D/R_p(D).
$$

The subgroup $R_p(D)$ is closed and normal, and every topological group automorphism of $D$ preserves
it. With the quotient topology, $D^{(p)}$ is a pro-$p$ group. The map

$$
D^{(p)}\longrightarrow\varprojlim_{N\in\mathcal N_p(D)}D/N,\qquad dR_p(D)\longmapsto(dN)_N
$$

is an isomorphism of topological groups. The limit consists of families compatible with the projections
$D/N\to D/M$ for $N\subseteq M$, with the subspace topology from the product of the discrete quotients.

The projection $q:D\to D^{(p)}$ is universal: for every pro-$p$ topological group $P$ and every
continuous homomorphism $f:D\to P$, there is a unique continuous homomorphism $u:D^{(p)}\to P$
with $u\circ q=f$.

## Depends on

- [Profinite groups](../../../../Topology/topological-groups/profinite-groups-and-their-finite-quotients/profinite-groups.md)
- [Pro-$p$ group](../../../../GroupTheory/profinite-and-topological-groups/free-pro-p-groups/is-pro-p.md)
- [Index of a subgroup](../../../../GroupTheory/group-basics/cosets-index-and-normality/subgroup-index.md)
- [Quotient group by a normal subgroup](../../../../GroupTheory/group-basics/quotient-group.md)
- [Quotient topology](../../../../Topology/topological-spaces/lattice-of-topologies-and-induced-topologies/quotient-topology.md)
- [Diagram of finite quotients as profinite groups](../../../../Topology/topological-groups/profinite-completion-of-topological-groups/diagram.md)
- [Product topology](../../../../Topology/topological-spaces/subspace-quotient-and-dependent-product-topologi/product-topology.md)
- [Subspace topology](../../../../Topology/topological-spaces/lattice-of-topologies-and-induced-topologies/subspace-topology.md)

## Proof depends on

- [First isomorphism theorem for groups](../../../../GroupTheory/group-basics/first-isomorphism-groups.md)
- [Lagrange's theorem](../../../../GroupTheory/group-basics/lagrange-theorem.md)
- [Open normal subgroups in identity neighbourhoods](../../../../Topology/topological-groups/open-subgroups-of-topological-groups/open-normal-subgroups-in-identity-neighbourhoods.md)
- [Homeomorphisms from a compact space to a Hausdorff space](../../../../Topology/compactness/maps-from-compact-to-hausdorff/homeomorphism-criterion.md)
- [Inducing a homomorphism on a quotient group](../../../../GroupTheory/group-basics/coset-spaces-and-quotient-groups/factoring-homomorphisms-through-quotients/inducing-a-homomorphism-on-a-quotient-group.md)

## Expansion

Record closure of $\mathcal N_p(D)$ under finite intersections and the correspondence between
its members and the open normal subgroups of $D^{(p)}$ under inverse image by $q$.

## Sources

- ATLAS, `IsProP` in `MathlibExt/GroupTheory/ProP.lean` and `ProfiniteGrp.OpenProfiniteCompletion.diagram`
  in `MathlibExt/Topology/Algebra/Group/OpenProfiniteCompletion.lean`, for the index and diagram
  conventions only. The result for the restricted diagram and its universal property is derived here.
