# Definitions reaching a point of a program

Let a program be given as a control-flow graph: a set of nodes, finite or infinite, which are statements, and directed edges between them, with an entry node that has no predecessors and is not an assignment. An assignment node $X = E$ is called a *definition* of the variable $X$.

Let $d$ be a definition of a variable $X$ and let $v$ be a node. The definition $d$ is said to *reach* the point after $v$ when there are an integer $k \ge 0$ and nodes $w_0, w_1, \dots, w_k$ with $w_0 = d$ and $w_k = v$ such that

- the graph has an edge from $w_i$ to $w_{i+1}$ for every $i$ with $0 \le i < k$;
- for every $i$ with $0 \le i \le k$, the node $w_i$ is $d$ itself or is not a definition of $X$.

In words, some path in the graph from $d$ to $v$ contains no definition of $X$ other than $d$, where both ends belong to the path. The path may visit a node more than once, $d$ included. It starts at $d$, which need not be reachable from the entry. In particular, $d$ reaches the point after $d$, by the path with $k = 0$.

See [Reaching definitions analysis](reaching-definitions-analysis.md) for the constraints on sets of definitions that the analysis solves, and [Reaching definitions analysis is a may analysis](../mem-reaching-definitions-of-reaches.md): the result of the analysis at $v$ contains every definition that reaches the point after $v$.

## Remarks

A definition $d$ is said to reach the point *before* a node $w$, for example a node that uses $X$, when it reaches the point after some predecessor of $w$. Here $w$ itself may be a definition of $X$. This is not part of the definition above.

## Sources

- A. C. Myers, *Reaching definitions and SSA*, lecture notes for CS 4120, Cornell University, 2022, <https://courses.cs.cornell.edu/courses/cs4120/2022sp/notes/reachdef/index.html>: the definition of reaching.
