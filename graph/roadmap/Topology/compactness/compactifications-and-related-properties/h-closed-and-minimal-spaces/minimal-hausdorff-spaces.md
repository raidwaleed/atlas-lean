# Minimal Hausdorff spaces and semiregular H-closed spaces

Let $(X, \tau)$ be a Hausdorff space, which may be empty.

- The space is *minimal Hausdorff* if every Hausdorff topology $\sigma$ on the set $X$ with $\sigma \subseteq \tau$ is equal to $\tau$.
- It is *H-closed* if it is closed in every Hausdorff space that contains it as a subspace.
- An open set is *regular open* if it is the interior of its closure. The space is *semiregular* if its regular open sets form a base of $\tau$.

Then $(X, \tau)$ is minimal Hausdorff if and only if it is H-closed and semiregular.

## Expansion

The regular open sets of $\tau$ are a base of a Hausdorff topology that is contained in $\tau$, so a minimal Hausdorff space is semiregular. If a Hausdorff space is not H-closed, some open cover has no finite subfamily with dense union. Fix a point $p$ and keep, among the open sets that contain $p$, only those that contain the complement of the closure of the union of some finite subfamily of the cover. This gives a strictly coarser Hausdorff topology. Conversely, let $(X, \tau)$ be H-closed and semiregular and let $\sigma \subseteq \tau$ be a Hausdorff topology. Let $R$ be regular open in $\tau$ and let $x \in R$. For each $y \notin R$ choose disjoint open sets $U_y$ and $V_y$ of $\sigma$ with $x \in U_y$ and $y \in V_y$. The sets $V_y$ together with $R$ form an open cover for $\tau$, so $R$ and finitely many of the $V_y$ have a union that is dense for $\tau$. The intersection of the corresponding sets $U_y$ is an open set of $\sigma$ that contains $x$ and is contained in the closure of $R$ for $\tau$, and so in the interior of this closure, which is $R$. So every regular open set of $\tau$ belongs to $\sigma$, and $\sigma = \tau$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the article of Katětov and in the book of Porter and Woods for the characterisation of minimal Hausdorff spaces, compare the statement with it and give the places.

## Depends on

- [Hausdorff space](../../../general-topology/hausdorff-separation/hausdorff-space.md)
- [Topological space](../../../topological-spaces/topological-space.md)
- [Subspace topology](../../../topological-spaces/lattice-of-topologies-and-induced-topologies/subspace-topology.md)
- [Closed set](../../../topological-spaces/open-and-closed-sets/closed-set.md)
- [Closure of a subset](../../../topological-spaces/open-and-closed-sets/closure-of-subset.md)
- [Interior of a subset](../../../topological-spaces/open-and-closed-sets/interior-of-subset.md)

## Proof depends on

- [H-closed spaces and open covers](h-closed-spaces-and-open-covers.md)

## Sources

- M. Katětov, *Über H-abgeschlossene und bikompakte Räume*, Časopis pro pěstování matematiky a fysiky 69 (1940), 36–49 (not read; unverified).
- J. R. Porter and R. G. Woods, *Extensions and Absolutes of Hausdorff Spaces*, Springer-Verlag, 1988 (not read; unverified).
