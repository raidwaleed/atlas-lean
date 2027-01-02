# Regular equipartitions of a graph

Let $G$ be a finite simple graph. An *equipartition* of the vertex set of $G$ is a partition $\{V_1, \dots, V_k\}$ into $k \ge 1$ nonempty classes whose sizes [pairwise differ by at most $1$](../../../../Combinatorics/set-partitions/equipartitions-of-finite-sets/nearly-equal-block-sizes.md); $k$ is its *order*. See [Positive orders of equipartitions of a finite set](../../../../Combinatorics/set-partitions/equipartitions-of-finite-sets/orders-of-equipartitions.md) for the orders that occur.

Let $\gamma$ be a real number. An equipartition $\{V_1, \dots, V_k\}$ is *$\gamma$-regular* if all but at most $\gamma \binom{k}{2}$ of the pairs $(V_i, V_j)$ with $1 \le i < j \le k$ are [$\gamma$-regular pairs](regular-pair-of-vertex-sets.md).

## Remarks

The source's claims beyond the statement above. Here the classes of a partition are nonempty, as the source defines densities only for nonempty sets. An equipartition *refines* another if each of its classes lies inside a class of the other.

Derived here: an equipartition of order $1$ has no pairs and is $\gamma$-regular for every $\gamma$.

## Sources

- N. Alon, E. Fischer, I. Newman and A. Shapira, "A combinatorial characterization of the testable graph properties: it's all about regularity", *SIAM Journal on Computing* 39(1):143–167, 2009, <https://doi.org/10.1137/060667177>, read in the authors' copy of the full version, <https://www.math.tau.ac.il/~asafico/charac.pdf>, which predates the journal version (its references list Fischer and Newman's SIAM paper as to appear); these locators follow that copy's numbering, and the journal version, whose numbering may differ, was not read: Section 2.1, the definitions of an equipartition, its order and a refinement, and Definition 2.2 ($\gamma$-regular equipartition). The remark on order $1$ is derived here.
