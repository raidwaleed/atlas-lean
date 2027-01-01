# Good pair $(X, A)$: a nonempty closed subspace $A$ of a topological space $X$ that is a deformation retract of some neighbourhood of $A$ in $X$

Let $X$ be a [topological space](../../../topological-spaces/topological-space.md) and $A \subseteq X$ a subspace. The pair $(X, A)$ is a *good pair* if $A$ is nonempty, $A$ is [closed](../../../topological-spaces/open-and-closed-sets/closed-set.md) in $X$, and there is a [neighborhood](../../../topological-spaces/neighbourhood-filters-and-limits/the-neighbourhood-filter-of-a-set.md) $V$ of $A$ in $X$ such that $A$ is a deformation retract of $V$. Here $V$ carries the [subspace topology](../../../topological-spaces/lattice-of-topologies-and-induced-topologies/subspace-topology.md), and being a deformation retract means there is a homotopy $F\colon V \times [0,1] \to V$ from the identity of $V$ to a retraction of $V$ onto $A$ with $F(a, t) = a$ for all $a \in A$ and $t \in [0,1]$.

See [Homotopy relative to a subspace](../../homotopy-theory/homotopy-relative-to-a-subspace.md).

## Sources

- Allen Hatcher, Algebraic Topology, Cambridge University Press, 2002.
