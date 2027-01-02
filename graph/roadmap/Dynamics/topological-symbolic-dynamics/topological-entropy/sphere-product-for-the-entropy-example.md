# The sphere product for the entropy example

For a positive integer $q$, put

$$
X_q=S^1\times(S^2)^{q+1}.
$$

Here $S^1$ and $S^2$ are the unit spheres centred at the origin in $\mathbb R^2$
and $\mathbb R^3$, respectively, with the
[subspace topology](../../../Topology/topological-spaces/lattice-of-topologies-and-induced-topologies/subspace-topology.md),
and $X_q$ has the
[product topology](../../../Topology/topological-spaces/subspace-quotient-and-dependent-product-topologi/product-topology.md).

## Remarks

Embed each factor by inclusion. This gives

$$
X_q\subset E_q=\mathbb R^2\times(\mathbb R^3)^{q+1},
$$

and the topology of $X_q$ is the subspace topology from $E_q$. This is not part of the formal statement.

## Sources

- ATLAS, [*A noninvertible C¹ map with zero entropy and homological growth, as a statement*](https://github.com/facebookresearch/atlas-lean/commit/8921593030753227e20a368fc267728b461bc88c) (9 December 2026, line 3, definition of $X_q$).
