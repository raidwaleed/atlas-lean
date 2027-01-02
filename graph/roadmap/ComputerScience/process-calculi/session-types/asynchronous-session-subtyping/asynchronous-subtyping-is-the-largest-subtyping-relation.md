# Asynchronous subtyping is the largest subtyping relation on binary session types

Let $L$ be a set of labels. On the binary session types over $L$, [asynchronous subtyping](asynchronous-subtyping-of-binary-session-types.md) $\le$ is itself a subtyping relation, that is, each of its pairs satisfies the four clauses with respect to $\le$. It contains every subtyping relation $\mathcal{R}$: if $(T, S) \in \mathcal{R}$, then $T \le S$.

The labels of a selection, a branching or an input context may repeat here. The clauses are then read entry by entry. In clause 2, for each entry $l_i : T_i$ of $T$ and each hole $k$, the selection in hole $k$ has an entry with the label $l_i$, and $S_{ki}$ is the continuation of one such entry. In clause 3, for each entry $l_j : S_j$ of the unfolded type, $T$ has an entry with the label $l_j$, and $T_j$ is the continuation of one such entry.

## Sources

- Mario Bravetti, Marco Carbone and Gianluigi Zavattaro, "Undecidability of asynchronous session subtyping", *Information and Computation* 256, 300–320, 2017, <https://doi.org/10.1016/j.ic.2017.07.010>; arXiv:1611.05026v3, <https://arxiv.org/abs/1611.05026v3>: Definition 2.4 (subtyping relations and asynchronous subtyping) of that version.
