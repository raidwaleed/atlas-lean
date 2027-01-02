# Every contiguous subwalk of a shortest walk is shortest

Let $G$ be a simple graph, not necessarily finite. Write $d_G(x,y)$ for the minimum number of edges in a walk from $x$ to $y$, with value $0$ if there is no such walk. Let $(v_0,\ldots,v_r)$ be a [walk](walk-in-a-simple-graph.md) in $G$ with $r=d_G(v_0,v_r)$.

Every [contiguous subwalk](../../contiguous-subwalks-of-a-graph-walk/a-walk-occurring-between-a-prefix-and-a-suffix.md), including a single vertex or the whole walk, has length equal to the distance between its endpoints:

$$
d_G(v_i,v_j)=j-i\qquad(0\le i\le j\le r).
$$

The distance-one case is chordlessness: adjacent vertices on the walk occur at consecutive positions.

## Sources

- Mathlib, [SimpleGraph.length_eq_dist_of_subwalk](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Combinatorics/SimpleGraph/Metric.lean#L360 "SimpleGraph.length_eq_dist_of_subwalk"), with [SimpleGraph.dist_eq_one_iff_adj](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Combinatorics/SimpleGraph/Metric.lean#L315 "SimpleGraph.dist_eq_one_iff_adj") for the meaning of distance one.
