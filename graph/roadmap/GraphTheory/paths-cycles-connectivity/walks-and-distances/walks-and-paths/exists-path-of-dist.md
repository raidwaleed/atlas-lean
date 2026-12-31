# Reachable vertices admit a shortest path

Let $u$ and $v$ be vertices of a simple graph $G$, not necessarily finite. Suppose some [walk](walk-in-a-simple-graph.md) in $G$ joins $u$ to $v$.

There is a walk from $u$ to $v$ with no repeated vertex whose length is the minimum number of edges among all walks from $u$ to $v$. For $u=v$ this is the path of length zero.

## Sources

- Mathlib, [SimpleGraph.Reachable.exists_path_of_dist](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Combinatorics/SimpleGraph/Metric.lean#L340 "SimpleGraph.Reachable.exists_path_of_dist").
