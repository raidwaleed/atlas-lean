# Reaching definitions analysis

Let a program be given as a control-flow graph: a set of nodes, finite or infinite, which are statements, and directed edges between them, with an entry node that has no predecessors and is not an assignment. An assignment node $X = E$ is called a *definition* of the variable $X$. Write $\mathrm{Defs}$ for the set of all definitions of the program and $\mathrm{pred}(v)$ for the set of predecessors of a node $v$.

The analysis uses a constraint variable $[\![v]\!] \subseteq \mathrm{Defs}$ for each node $v$. Put

$$\mathrm{JOIN}(v) = \bigcup_{w \in \mathrm{pred}(v)} [\![w]\!],$$

which is empty when $v$ has no predecessors, and write $S \downarrow X$ for the set $S \subseteq \mathrm{Defs}$ without the definitions of $X$. The constraints are

- $[\![v]\!] = (\mathrm{JOIN}(v) \downarrow X) \cup \{v\}$ for an assignment $v$ of the form $X = E$;
- $[\![v]\!] = \mathrm{JOIN}(v)$ for every other node $v$.

Order the families $([\![v]\!])_v$ of subsets of $\mathrm{Defs}$ by inclusion at every node. The right-hand sides are monotone in the family, so the constraints have a least solution. The result of *reaching definitions analysis* is this least solution. In particular, $[\![\mathit{entry}]\!] = \emptyset$ in the result, since the entry has no predecessors and is not an assignment.

See [The result of reaching definitions analysis is the least solution](../is-least-reaching-definitions.md) for the property that defines the result, [Definitions reaching a point of a program](definitions-reaching-a-point-of-a-program.md) for the paths in the graph that the analysis is about, [Reaching definitions as the union over all paths](../is-lub-path-values-reaching-definitions.md) for the result on a finite graph whose nodes are all reachable from the entry, and [The work-list algorithm computes reaching definitions](../work-list-reaching-definitions.md) for its computation on a finite graph.

## Remarks

The set $[\![v]\!]$ approximates the set of definitions that may reach the point after $v$ in an execution, for executions that follow the edges of the graph and in which every visited assignment writes its variable. It contains every definition that [reaches this point along some path in the graph](definitions-reaching-a-point-of-a-program.md); see [Reaching definitions analysis is a may analysis](../mem-reaching-definitions-of-reaches.md). A path in the graph need not be the path of an execution, so $[\![v]\!]$ can contain definitions that reach this point in no execution. The analysis is a *forward* analysis, since the constraint of a node uses the values at its predecessors, and a *may* analysis, since it joins these values by union. This is not part of the definition.

For an assignment $v$ to $X$, let $\mathit{gen}[v] = \{v\}$ and let $\mathit{kill}[v]$ be the set of all definitions of $X$, with $v$ among them; for every other node let both sets be empty. Then the right-hand side of the constraint of $v$ is the transfer function $\ell \mapsto \mathit{gen}[v] \cup (\ell \setminus \mathit{kill}[v])$ applied to $\mathrm{JOIN}(v)$; see [Gen and kill form of the constraints](../constraint-eq-gen-union-diff-kill.md). This is not part of the definition.

## Sources

- A. Møller and M. I. Schwartzbach, *Static Program Analysis*, lecture notes, Aarhus University, version of October 15, 2026, <https://cs.au.dk/~amoeller/spa/>: Section 5.7 (the lattice of assignments, $\mathrm{JOIN}$ over predecessors and the constraint for assignments) and Section 5.8 (forward and may analyses).
- A. C. Myers, *Reaching definitions and SSA*, lecture notes for CS 4120, Cornell University, 2022, <https://courses.cs.cornell.edu/courses/cs4120/2022sp/notes/reachdef/index.html>: the definition of reaching, the dataflow equations $\mathit{in}[n] = \bigcup_{n' \prec n} \mathit{out}[n']$ and $\mathit{out}[n] = \mathit{gen}[n] \cup (\mathit{in}[n] - \mathit{kill}[n])$, and the gen and kill table.

## Related topics

- [Monotone frameworks and the work-list algorithm](../monotone-frameworks-and-the-worklist-algorithm.md)
- [Gen/kill transfer functions are distributive](gen-kill-transfer-functions-are-distributive.md)
