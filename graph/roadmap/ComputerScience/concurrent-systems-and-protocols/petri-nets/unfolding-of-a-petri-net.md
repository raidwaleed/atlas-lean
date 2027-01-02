# Unfolding of a Petri net

Let $N_0$ be a [Petri net](petri-nets-with-possibly-infinite-node-sets.md), with possibly infinite sets of places and transitions. A [branching process](branching-processes-of-a-petri-net.md) $(N_1, \pi_1)$ of $N_0$ is *below* a branching process $(N_2, \pi_2)$ of $N_0$ when there is a [homomorphism](homomorphisms-of-petri-nets.md) $f$ from $N_1$ to $N_2$ that is injective on places and on transitions and commutes with the maps to $N_0$, that is, $\pi_2 \circ f = \pi_1$.

A branching process of $N_0$ is an *unfolding* of $N_0$ when it is the largest one: every branching process of $N_0$ is below it.

See [Existence of the unfolding of a Petri net](existence-of-the-unfolding-of-a-petri-net.md) for existence and [Uniqueness of the unfolding of a Petri net](uniqueness-of-the-unfolding-of-a-petri-net.md) for uniqueness up to isomorphism.

## Sources

- P. Hannibal, *(Un)decidability bounds of the synthesis problem for Petri games*, in *Proceedings of the 14th International Symposium on Games, Automata, Logics, and Formal Verification (GandALF 2023)*, Electronic Proceedings in Theoretical Computer Science 390, pp. 115–131, doi:10.4204/EPTCS.390.8, arXiv:2310.01000v1, the proceedings version: branching processes, their order and unfoldings (§2, pp. 116–117). <https://arxiv.org/abs/2310.01000v1>
