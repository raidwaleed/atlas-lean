# Winning strategies for Petri games

Let $G$ be a [Petri game](petri-games-and-winning-strategies.md): a finite safe Petri net $N_0$ whose places are divided into system places $\mathcal P^S$ and environment places $\mathcal P^E$, with a set $\mathcal B$ of sets of places, the bad markings. Let $(N, \pi)$ be a [branching process](../../../../ComputerScience/concurrent-systems-and-protocols/petri-nets/branching-processes-of-a-petri-net.md) of $N_0$. Two nodes of $N$ are *concurrent* when neither is a [causal predecessor](../../../../ComputerScience/concurrent-systems-and-protocols/petri-nets/occurrence-nets.md) of the other and they are not in conflict. For a place $p$ of $N$, $\mathit{post}(p)$ is the set of transitions of $N$ with $p$ in their preset. For a reachable marking $M$ of $N$, $\pi(M)$ is the marking of $N_0$ whose number of tokens on a place $q$ is the sum of $M(p)$ over the places $p$ with $\pi(p) = q$.

The branching process $\sigma = (N, \pi)$ is a *winning strategy* for $G$ when it has the following four properties.

- *Justified refusal*: if $C$ is a set of places of $N$, any two distinct ones of which are concurrent, and $t$ a transition of $N_0$ with $\pi(C) = \mathit{pre}(t)$, and no transition $t'$ of $N$ has $\pi(t') = t$ and preset $C$, then some place $p \in C$ has $\pi(p) \in \mathcal P^S$ and $t \notin \pi(\mathit{post}(p))$.
- *Safety*: for every reachable marking $M$ of $N$ and every bad marking $b \in \mathcal B$, some place of $b$ has no token at $\pi(M)$; the places of a bad marking are never all marked at once.
- *Determinism*: for every place $p$ of $N$ with $\pi(p) \in \mathcal P^S$ and every reachable marking $M$ of $N$ with a token on $p$, at most one transition of $\mathit{post}(p)$ is enabled at $M$.
- *Deadlock avoidance*: at every reachable marking $M$ of $N$ some transition of $N$ is enabled whenever some transition of $N_0$ is enabled at $\pi(M)$.

See [Petri nets with possibly infinitely many places and transitions](../../../../ComputerScience/concurrent-systems-and-protocols/petri-nets/petri-nets-with-possibly-infinite-node-sets.md) for enabled transitions and reachable markings, and [Synthesis problem for Petri games](synthesis-problem-for-petri-games.md) for the question whether a Petri game has a winning strategy.

## Sources

- P. Hannibal, *(Un)decidability bounds of the synthesis problem for Petri games*, in *Proceedings of the 14th International Symposium on Games, Automata, Logics, and Formal Verification (GandALF 2023)*, Electronic Proceedings in Theoretical Computer Science 390, pp. 115–131, doi:10.4204/EPTCS.390.8, arXiv:2310.01000v1, the proceedings version: winning strategies (§2, p. 118). Conventions: the source writes the safety property as $\pi(M) \notin \mathcal B$ (§2, p. 118), but it uses bad markings as sets of places that must not be marked together (§1, p. 115; §2, p. 119); the safety property above reads them in that sense. <https://arxiv.org/abs/2310.01000v1>
