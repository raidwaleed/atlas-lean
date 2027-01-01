# Homomorphisms of Petri nets

Let $N_1 = (\mathcal P_1, \mathcal T_1, \mathit{pre}_1, \mathit{post}_1, \mathit{In}_1)$ and $N_2 = (\mathcal P_2, \mathcal T_2, \mathit{pre}_2, \mathit{post}_2, \mathit{In}_2)$ be [Petri nets](petri-nets-with-possibly-infinite-node-sets.md), with possibly infinite sets of places and transitions. A *homomorphism* $h$ from $N_1$ to $N_2$ maps places to places and transitions to transitions so that it restricts to

- a bijection from $\mathit{pre}_1(t)$ onto $\mathit{pre}_2(h(t))$ for every transition $t$ of $N_1$,
- a bijection from $\mathit{post}_1(t)$ onto $\mathit{post}_2(h(t))$ for every transition $t$ of $N_1$,
- a bijection from $\mathit{In}_1$ onto $\mathit{In}_2$.

## Sources

- P. Hannibal, *(Un)decidability bounds of the synthesis problem for Petri games*, in *Proceedings of the 14th International Symposium on Games, Automata, Logics, and Formal Verification (GandALF 2023)*, Electronic Proceedings in Theoretical Computer Science 390, pp. 115–131, doi:10.4204/EPTCS.390.8, arXiv:2310.01000v1, the proceedings version: homomorphisms of Petri nets (§2, pp. 116–117). <https://arxiv.org/abs/2310.01000v1>
