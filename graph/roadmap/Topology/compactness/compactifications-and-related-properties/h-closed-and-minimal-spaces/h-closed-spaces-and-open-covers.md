# H-closed spaces and open covers

A Hausdorff space $X$ is *H-closed* if it is closed in every Hausdorff space that contains it: whenever $Y$ is a Hausdorff space and $X$ is a subspace of $Y$, the set $X$ is closed in $Y$.

Let $X$ be a Hausdorff space, which may be empty. Then $X$ is H-closed if and only if every family $\mathcal U$ of open subsets of $X$ with union $X$ has a finite subfamily whose union is dense in $X$. Here the finite subfamily may be empty, and its union is then the empty set.

## Expansion

Suppose that every open cover has a finite subfamily with dense union, let $X$ be a subspace of a Hausdorff space $Y$, and let $y$ be a point of $Y$ outside $X$. Separate each point $x$ of $X$ from $y$ by disjoint open sets of $Y$. Finitely many of the open sets around points of $X$ have a union whose trace on $X$ is dense in $X$, and the intersection of the corresponding open sets around $y$ is an open set that contains $y$ and does not meet $X$. Conversely, let $\mathcal U$ be an open cover for which no finite subfamily has a dense union. Add a point $p$ to $X$ and take as its neighbourhoods the sets that contain $p$ and the complement in $X$ of the closure of the union of some finite subfamily of $\mathcal U$. The result is a Hausdorff space that contains $X$ as a subspace that is not closed. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the memoir of Alexandroff and Urysohn and in the book of Porter and Woods for the characterisation of H-closed spaces by open covers, compare the statement with it and give the places.

## Depends on

- [Hausdorff space](../../../general-topology/hausdorff-separation/hausdorff-space.md)
- [Subspace topology](../../../topological-spaces/lattice-of-topologies-and-induced-topologies/subspace-topology.md)
- [Closed set](../../../topological-spaces/open-and-closed-sets/closed-set.md)
- [Dense subset of a topological space](../../../topological-spaces/open-and-closed-sets/dense-subset.md)

## Proof depends on

- [Topological space](../../../topological-spaces/topological-space.md), for the topology on the space with one more point
- [Closure of a subset](../../../topological-spaces/open-and-closed-sets/closure-of-subset.md)

## Sources

- P. Alexandroff and P. Urysohn, *Mémoire sur les espaces topologiques compacts*, Verhandelingen der Koninklijke Akademie van Wetenschappen te Amsterdam 14 (1929), 1–96 (not read; unverified).
- J. R. Porter and R. G. Woods, *Extensions and Absolutes of Hausdorff Spaces*, Springer-Verlag, 1988 (not read; unverified).
