# K-player Petri games

Let $G$ be a [Petri game](petri-games-and-winning-strategies.md) with the finite set $\mathcal P$ of places, and let $K \in \mathbb N$. The game $G$ is a *$K$-player Petri game* if every reachable marking $M$ of its net has at most $K$ tokens, counted on system places and environment places together:

$$
\sum_{p \in \mathcal P} M(p) \le K .
$$

See [Petri nets with possibly infinitely many places and transitions](../../../../ComputerScience/concurrent-systems-and-protocols/petri-nets/petri-nets-with-possibly-infinite-node-sets.md) for reachable markings.

## Sources

- P. Hannibal, *(Un)decidability bounds of the synthesis problem for Petri games*, in *Proceedings of the 14th International Symposium on Games, Automata, Logics, and Formal Verification (GandALF 2023)*, Electronic Proceedings in Theoretical Computer Science 390, pp. 115–131, doi:10.4204/EPTCS.390.8, arXiv:2310.01000v1, the proceedings version: $K$-player Petri games (§3, p. 120). <https://arxiv.org/abs/2310.01000v1>
