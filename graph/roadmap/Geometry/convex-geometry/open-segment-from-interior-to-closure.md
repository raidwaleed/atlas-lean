# Open segments from the interior to the closure of a convex set

Let $K$ be a field equipped with a partial order, and let $E$ be a vector space over $K$. Suppose the additive group of $E$ is a topological group and the map $v\mapsto cv$ is continuous for each fixed $c\in K$.

Let $C\subseteq E$ be convex: for $u,v\in C$ and nonnegative $a,b\in K$ with $a+b=1$, we have $au+bv\in C$. If $x$ is in the interior of $C$ and $y$ is in its closure, then the open segment from $x$ to $y$ lies in the interior of $C$:

$$
\{ax+by : a,b\in K,\ a>0,\ b>0,\ a+b=1\}\subseteq\operatorname{int}(C).
$$

The endpoints need not be distinct. If no such positive weights exist, the open segment is empty.

## Sources

- The mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, `Mathlib/Analysis/Convex/Topology.lean`, lines 81–83 and 142–145 (`Convex.openSegment_interior_closure_subset_interior`); in the same directory, `Basic.lean`, lines 72–74 (`convex_iff_add_mem`), and `Segment.lean`, lines 55–56 (`openSegment`).
