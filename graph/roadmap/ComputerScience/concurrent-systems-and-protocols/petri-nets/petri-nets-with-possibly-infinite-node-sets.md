# Petri nets with possibly infinitely many places and transitions

A *Petri net* $N = (\mathcal P, \mathcal T, \mathit{pre}, \mathit{post}, \mathit{In})$ has disjoint, possibly infinite, sets $\mathcal P$ of *places* and $\mathcal T$ of *transitions*, maps $\mathit{pre}$ from transitions to nonempty finite sets of places and $\mathit{post}$ from transitions to finite, possibly empty, sets of places, and an *initial marking* $\mathit{In} \subseteq \mathcal P$, which may be infinite. The sets $\mathit{pre}(t)$ and $\mathit{post}(t)$ are the *preset* and the *postset* of the transition $t$.

See [Place/transition Petri nets](place-transition-petri-nets.md) for finite nets with arc weights.

## Remarks

The source's claims beyond the statement above. The net is *finite* if $\mathcal P \cup \mathcal T$ is finite. For a place $p$, $\mathit{pre}(p)$ is the set of transitions $t$ with $p \in \mathit{post}(t)$, and $\mathit{post}(p)$ the set of transitions $t$ with $p \in \mathit{pre}(t)$.

A *marking* $M$ is a multiset of places, that is, a number $M(p) \in \mathbb N$ of tokens on each place $p$; the initial marking has one token on each place of $\mathit{In}$ and none elsewhere. A transition $t$ is *enabled* at a marking $M$ if $\mathit{pre}(t) \subseteq M$, and *firing* it yields $M - \mathit{pre}(t) + \mathit{post}(t)$. A marking is *reachable* if some finite, possibly empty, sequence of successively enabled transitions leads to it from $\mathit{In}$. The net is *safe* if every reachable marking puts at most one token on each place.

These remarks are not part of the formal statement.

## Sources

- P. Hannibal, *(Un)decidability bounds of the synthesis problem for Petri games*, in *Proceedings of the 14th International Symposium on Games, Automata, Logics, and Formal Verification (GandALF 2023)*, Electronic Proceedings in Theoretical Computer Science 390, pp. 115–131, doi:10.4204/EPTCS.390.8, arXiv:2310.01000v1, the proceedings version: Petri nets (§2, pp. 116–117). <https://arxiv.org/abs/2310.01000v1>
