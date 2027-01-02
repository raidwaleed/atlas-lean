# Continuity on a set passes to subsets

Let $X$ and $Y$ be [topological spaces](../topological-space.md), $f:X\to Y$ a map and
$B\subseteq A\subseteq X$. If $f$ is [continuous](../continuous-map.md) on $A$, then it is
continuous on $B$. Here both sets carry the
[subspace topology](../lattice-of-topologies-and-induced-topologies/subspace-topology.md)
from $X$. No continuity outside $A$ is assumed, and $B$ may be empty.

## Sources

- The mathlib Community, *mathlib4*, [`ContinuousOn.mono`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/ContinuousOn.lean#L325-L326).
