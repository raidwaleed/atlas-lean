# Petri games

Let $N_0 = (\mathcal P, \mathcal T, \mathit{pre}, \mathit{post}, \mathit{In})$ be a [Petri net](../../../../ComputerScience/concurrent-systems-and-protocols/petri-nets/petri-nets-with-possibly-infinite-node-sets.md) with finite sets $\mathcal P$ of places and $\mathcal T$ of transitions that is *safe*: every reachable marking puts at most one token on each place. Here a transition $t$ is enabled at a marking if each place of $\mathit{pre}(t)$ has a token, firing it takes one token from each place of $\mathit{pre}(t)$ and puts one on each place of $\mathit{post}(t)$, and a marking is reachable if a finite, possibly empty, sequence of successively enabled transitions leads to it from the marking with one token on each place of $\mathit{In}$ and none elsewhere.

A *Petri game* $G = (\mathcal P^S, \mathcal P^E, \mathcal T, \mathit{pre}, \mathit{post}, \mathit{In}, \mathcal B)$ is such a net $N_0$ whose places are divided into *system places* $\mathcal P^S$ and *environment places* $\mathcal P^E$, every place being exactly one of the two, together with a set $\mathcal B$ of sets of places, the *bad markings*.

See [Winning strategies for Petri games](winning-strategies-for-petri-games.md), [Synthesis problem for Petri games](synthesis-problem-for-petri-games.md) and [K-player Petri games](k-player-petri-games.md) for three notions that are defined for a Petri game.

## Remarks

The source's claims beyond the statement above. Tokens on system places are called *system players*, and tokens on environment places *environment players*. The set $\mathcal B$ is a *global safety condition*; a *local safety condition* is the special case in which every bad marking consists of a single place. See [Single-place bad markings and winning strategies for Petri games](single-place-bad-markings-and-winning-strategies.md) for what this means for a winning strategy.

These remarks are not part of the formal statement.

## Sources

- P. Hannibal, *(Un)decidability bounds of the synthesis problem for Petri games*, in *Proceedings of the 14th International Symposium on Games, Automata, Logics, and Formal Verification (GandALF 2023)*, Electronic Proceedings in Theoretical Computer Science 390, pp. 115–131, doi:10.4204/EPTCS.390.8, read as arXiv:2310.01000v1, the proceedings version: Petri games (§2, p. 118); local and global safety conditions (§1, p. 115, and §4, p. 129). <https://arxiv.org/abs/2310.01000v1>
