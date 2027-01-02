# Infection-free configurations of the network SIRS epidemic

Let $G$ be a finite simple graph with adjacency matrix $A=(a_{ij})$. A configuration $x$ gives each vertex $i$ a state $x_i\in\{S,I,R\}$. For real numbers $\beta,\delta,\gamma,\sigma$ define the entry from a configuration $x$ to a configuration $y\ne x$ of a matrix as the sum of the following numbers over the changes of one vertex $i$ that turn $x$ into $y$:

- from $S$ to $I$ with $\beta\sum_ja_{ij}\mathbf 1\{x_j=I\}$;
- from $I$ to $R$ with $\delta$;
- from $R$ to $S$ with $\gamma$;
- from $S$ to $R$ with $\sigma$ (vaccination).

The diagonal entry at $x$ is minus the sum of the entries from $x$ to all $y\ne x$.

If no vertex is infected in $x$ and some vertex is infected in $y$, then the entry from $x$ to $y$ is $0$. For $\beta,\delta,\gamma,\sigma\ge 0$ the entries from $x$ to $y\ne x$ are the transition rates of the continuous-time Markov chain of the network SIRS epidemic with vaccination, so the set of infection-free configurations is closed: the chain does not leave it.

See [Almost sure extinction of the SIRS epidemic on a finite graph with positive recovery rate](almost-sure-extinction-of-the-sirs-epidemic-on-a-finite-graph.md) for the entry into this set on a finite connected simple graph when $\beta,\gamma,\sigma\ge 0$ and $\delta>0$.

## Remarks

The source's claims beyond the statement above. If $\beta,\delta\ge 0$ and $\gamma,\sigma>0$, any two infection-free configurations can be reached from each other, so they form a closed class. This reachability is derived here.

## Sources

- Stefania Ottaviano and Stefano Bonaccorsi, "Some aspects of the Markovian SIRS epidemic on networks and its mean-field approximation", arXiv:1912.11287 (2019), Section 2 (The Exact Model), <https://doi.org/10.48550/arXiv.1912.11287>.
