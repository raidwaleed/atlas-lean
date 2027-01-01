# Single-place bad markings and winning strategies for Petri games

Let $\sigma = (N, \pi)$ be a [winning strategy](winning-strategies-for-petri-games.md) for a [Petri game](petri-games-and-winning-strategies.md) with the set $\mathcal B$ of bad markings, and let $p$ be a place of the game with $\{p\} \in \mathcal B$. Then, for every reachable marking $M$ of $N$, the marking $\pi(M)$ has no token on $p$.

## Remarks

The source's claims beyond the statement above. For a local safety condition, in which every bad marking consists of a single place, a winning strategy never marks any of these bad places.

These remarks are not part of the formal statement.

## Sources

- P. Hannibal, *(Un)decidability bounds of the synthesis problem for Petri games*, in *Proceedings of the 14th International Symposium on Games, Automata, Logics, and Formal Verification (GandALF 2023)*, Electronic Proceedings in Theoretical Computer Science 390, pp. 115–131, doi:10.4204/EPTCS.390.8, arXiv:2310.01000v1, the proceedings version: local safety conditions (§1, p. 115, and §4, p. 129). <https://arxiv.org/abs/2310.01000v1>
