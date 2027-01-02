# Quotient of a profinite extension by a characteristic subgroup of the kernel

Let $1\to D\xrightarrow{i}E\xrightarrow{\pi}G\to 1$ be a short exact sequence of profinite groups
with continuous homomorphisms. Let $C$ be a closed subgroup of $D$ that is characteristic in the
topological sense: $\alpha(C)=C$ for every group automorphism $\alpha$ of $D$ that is a homeomorphism.

Then $C$ is normal in $D$, and $i(C)$ is closed and normal in $E$. With the quotient topologies,
there is a short exact sequence of profinite groups

$$
1\longrightarrow D/C\xrightarrow{\bar i}E/i(C)\xrightarrow{\bar\pi}G\longrightarrow 1,
\qquad \bar i(dC)=i(d)i(C),\quad \bar\pi(ei(C))=\pi(e).
$$

Here $\bar i$ identifies $D/C$ homeomorphically with the kernel of $\bar\pi$, and $\bar\pi$ induces
an isomorphism of topological groups from $(E/i(C))/\bar i(D/C)$ to $G$.

## Depends on

- [Profinite groups](../../../../Topology/topological-groups/profinite-groups-and-their-finite-quotients/profinite-groups.md)
- [Group extension](../../../../GroupTheory/extensions-and-cohomology/semidirect-products-and-split-extensions/group-extension.md)
- [Quotient group by a normal subgroup](../../../../GroupTheory/group-basics/quotient-group.md)
- [Quotient topology](../../../../Topology/topological-spaces/lattice-of-topologies-and-induced-topologies/quotient-topology.md)

## Proof depends on

- [Open normal subgroups in identity neighbourhoods](../../../../Topology/topological-groups/open-subgroups-of-topological-groups/open-normal-subgroups-in-identity-neighbourhoods.md)
- [Homeomorphisms from a compact space to a Hausdorff space](../../../../Topology/compactness/maps-from-compact-to-hausdorff/homeomorphism-criterion.md)
- [Inducing a homomorphism on a quotient group](../../../../GroupTheory/group-basics/coset-spaces-and-quotient-groups/factoring-homomorphisms-through-quotients/inducing-a-homomorphism-on-a-quotient-group.md)
- [First isomorphism theorem for groups](../../../../GroupTheory/group-basics/first-isomorphism-groups.md)
- [Third isomorphism theorem for groups](../../../../GroupTheory/group-basics/homomorphisms-and-isomorphism-theorems/third-isomorphism-theorem.md)

## Expansion

Record profiniteness of quotients by closed normal subgroups and the topological third isomorphism
theorem for two nested closed normal subgroups of a profinite group.

## Sources

- The mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`,
  `GroupExtension` in `Mathlib.GroupTheory.GroupExtension.Defs` and `QuotientGroup.instTopologicalSpace`
  in `Mathlib.Topology.Algebra.Group.Quotient`, for the extension and topology conventions only.
  The result for a topologically characteristic subgroup is derived here.
