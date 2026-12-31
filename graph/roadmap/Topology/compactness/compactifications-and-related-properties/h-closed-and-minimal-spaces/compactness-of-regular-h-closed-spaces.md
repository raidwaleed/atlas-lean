# Compactness of regular H-closed spaces

A Hausdorff space $X$ is *H-closed* if it is closed in every Hausdorff space that contains it as a subspace. A topological space $X$ is *regular* if for every closed set $F \subseteq X$ and every point $x \in X \setminus F$ there are disjoint open sets $U$ and $V$ of $X$ with $x \in U$ and $F \subseteq V$.

If $X$ is a Hausdorff space that is regular and H-closed, then $X$ is compact.

## Expansion

Let $\mathcal U$ be an open cover of $X$. By regularity each point $x$ of $X$ has an open neighbourhood $W_x$ whose closure is contained in a member of $\mathcal U$. As $X$ is H-closed, finitely many of the sets $W_x$ have a union that is dense in $X$. The closure of a finite union is the union of the closures, so the closures of these finitely many sets cover $X$, and so do the corresponding members of $\mathcal U$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the memoir of Alexandroff and Urysohn and in the book of Engelking for the compactness of regular H-closed spaces, compare the statement and the separation that is assumed with them and give the places.

## Depends on

- [Hausdorff space](../../../general-topology/hausdorff-separation/hausdorff-space.md)
- [Compact space](../../../topological-spaces/compact-space.md)
- [Subspace topology](../../../topological-spaces/lattice-of-topologies-and-induced-topologies/subspace-topology.md)
- [Closed set](../../../topological-spaces/open-and-closed-sets/closed-set.md)
- [Disjoint open sets enclosing the given sets](../../../general-topology/hausdorff-separation/separated-neighbourhoods-of-two-sets/disjoint-open-sets-enclosing-the-given-sets.md)

## Proof depends on

- [H-closed spaces and open covers](h-closed-spaces-and-open-covers.md)
- [A finite union of closed sets is closed](../../../topological-spaces/open-and-closed-sets/closed-sets-finite-union-closed.md)

## Sources

- P. Alexandroff and P. Urysohn, *Mémoire sur les espaces topologiques compacts*, Verhandelingen der Koninklijke Akademie van Wetenschappen te Amsterdam 14 (1929), 1–96 (not read; unverified).
- R. Engelking, *General Topology*, revised and completed edition, Heldermann Verlag, 1989 (not read; unverified).
