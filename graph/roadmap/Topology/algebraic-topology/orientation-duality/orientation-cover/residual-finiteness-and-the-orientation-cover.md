# Residual finiteness passes between a nonorientable manifold and its orientation cover

Let $M$ be a connected nonorientable $n$-manifold (a Hausdorff space in which every point has an open neighbourhood homeomorphic to $\mathbb R^n$), let $p\colon\widetilde M\to M$ be its orientation cover, and let $\tilde m\in\widetilde M$ and $m=p(\tilde m)$. Then:

1. $\widetilde M$ is a connected orientable $n$-manifold, and it is compact if $M$ is compact.
2. The homomorphism $p_*\colon\pi_1(\widetilde M,\tilde m)\to\pi_1(M,m)$ is injective, and its image is a normal subgroup of index two.
3. The group $\pi_1(M,m)$ is residually finite if and only if $\pi_1(\widetilde M,\tilde m)$ is.

So, for a fixed $n$, if the fundamental group of every compact connected orientable $n$-manifold is residually finite, then so is that of every compact connected nonorientable $n$-manifold.

## Depends on

- [The orientation cover $\widetilde M \to M$ of a manifold](orientation-double-cover.md)
- [R-orientation of a topological manifold](../homological-orientation.md), for orientability
- [Compact space](../../../topological-spaces/compact-space.md) and [connected space](../../../general-topology/connectedness/connected-space.md)
- [Fundamental group at a base point](../../fundamental-group/fundamental-group.md)
- [Residually finite group](../../../../GroupTheory/profinite-and-topological-groups/profinite-groups-and-residual-finiteness/residually-finite-group.md)
- [Index of a subgroup](../../../../GroupTheory/group-basics/cosets-index-and-normality/subgroup-index.md)

## Proof depends on

- [The orientation cover $\widetilde M \to M$ of a manifold is a two-sheeted covering space](orientation-double-cover-is-covering.md) and [it is an orientable manifold](orientation-double-cover-orientable.md)
- [A nonempty connected manifold is orientable iff its orientation cover has two components](orientable-iff-orientation-cover-two-components.md) and [connected double covers](../../covering-spaces-and-quotient-coverings/connected-double-covers-and-nonzero-characters.md), for the connectedness of $\widetilde M$
- A covering map is injective on homotopy classes of paths with fixed endpoints (Mathlib, `IsCoveringMap.injective_path_homotopic_map`), for the injectivity of $p_*$.
- [Sheets of a path-connected cover correspond to cosets of the image subgroup](../../covering-spaces-and-quotient-coverings/number-of-sheets-equals-index-of-image-subgroup.md) and [a subgroup of index two is normal](../../../../GroupTheory/group-basics/cosets-index-and-normality/index-two-subgroup-is-normal.md)
- [(Residually finite)-by-finite groups are residually finite](../../../../GroupTheory/free-groups/free-products/residually-finite-by-finite.md)

## Sources

- Allen Hatcher, *Algebraic Topology*, Cambridge University Press, 2002 (online edition), §3.3, p. 234, for the orientation cover, and §1.3, Proposition 1.32, p. 61, for the index of the image subgroup (not read; unverified).
- The passage to residual finiteness is derived here.
