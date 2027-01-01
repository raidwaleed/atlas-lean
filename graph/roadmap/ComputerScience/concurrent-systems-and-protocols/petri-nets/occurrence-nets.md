# Occurrence nets

Let $N = (\mathcal P, \mathcal T, \mathit{pre}, \mathit{post}, \mathit{In})$ be a [Petri net](petri-nets-with-possibly-infinite-node-sets.md), with possibly infinite sets $\mathcal P$ of places and $\mathcal T$ of transitions; its *nodes* are the elements of $\mathcal P \cup \mathcal T$. For every transition $t$, a *flow step* goes from each place of $\mathit{pre}(t)$ to $t$, and from $t$ to each place of $\mathit{post}(t)$.

A node $x$ is a *causal predecessor* of a node $y$, written $x \le y$, if $x = y$ or $y$ is reached from $x$ by a nonempty finite chain of flow steps. Nodes $x_1$ and $x_2$, which may be equal, are *in conflict* when some distinct transitions $t_1 \le x_1$ and $t_2 \le x_2$ share a place of their presets.

The net $N$ is an *occurrence net* when the following hold.

- It is acyclic: no nonempty chain of flow steps leads from a node to itself.
- Every node has finitely many causal predecessors.
- Every place is in the postset of at most one transition.
- No transition is in conflict with itself.
- The initial marking $\mathit{In}$ consists of the places that are in the postset of no transition.

## Remarks

The source's claims beyond the statement above. Two nodes are *concurrent* when neither is a causal predecessor of the other and they are not in conflict.

These remarks are not part of the formal statement.

## Sources

- P. Hannibal, *(Un)decidability bounds of the synthesis problem for Petri games*, in *Proceedings of the 14th International Symposium on Games, Automata, Logics, and Formal Verification (GandALF 2023)*, Electronic Proceedings in Theoretical Computer Science 390, pp. 115–131, doi:10.4204/EPTCS.390.8, arXiv:2310.01000v1, the proceedings version: causality, conflict, concurrency and occurrence nets (§2, pp. 116–117). <https://arxiv.org/abs/2310.01000v1>
