# Mean extinction time of the Markovian network SIRS epidemic

Let $G$ be a finite connected simple graph on $N$ vertices with adjacency matrix $A=(a_{ij})$, and let $\lambda_1(A)$ be the spectral radius of $A$, the largest modulus of its eigenvalues. Consider the Markovian SIRS epidemic on $G$ without vaccination, with rates $\beta,\delta,\gamma\ge 0$: a continuous-time Markov chain on the configurations $X\in\{S,I,R\}^N$ in which a susceptible vertex $i$ becomes infected at rate $\beta\sum_ja_{ij}\mathbf 1\{X_j=I\}$, an infected vertex recovers at rate $\delta$, and a recovered vertex becomes susceptible again at rate $\gamma$. Let

$$T=\inf\{t\ge 0:\ X_i(t)\ne I\text{ for every vertex }i\}$$

be the extinction time of the infection.

If $\beta\lambda_1(A)<\delta$, then, for every initial configuration,

$$\mathbb E\,T\le\frac{\log N+1}{\delta-\beta\lambda_1(A)} .$$

In particular, $\mathbb E\,T\le(\log N+1)/c$ for every such graph and all such rates with $\delta-\beta\lambda_1(A)\ge c$, where $c>0$ is a fixed number: along a sequence of such graphs and rates with $N\ge 2$ the infection dies out in time $O(\log N)$ in expectation. An example is a sequence of connected $k$-regular graphs with fixed $k\ge 1$ and fixed rates such that $\beta k<\delta$, since $\lambda_1(A)=k$ for a $k$-regular graph.

See [Almost sure extinction of the SIRS epidemic on a finite graph with positive recovery rate](almost-sure-extinction-of-the-sirs-epidemic-on-a-finite-graph.md) for a finite connected simple graph, also with vaccination, and [Fast die-out, expected extinction time](../../sis-extinction-times-on-finite-graphs/lintegral-extinction-time-le.md) for the SIS epidemic on a finite connected simple graph with recovery rate $1$ and infection rate $\beta>0$ such that $\beta\lambda_1(A)<1$.

## Remarks

The source's claims beyond the statement above. The bound also holds with vaccination, when a susceptible vertex becomes recovered at a further rate $\sigma\ge 0$.

## Proof sketch

Put $\kappa=\delta-\beta\lambda_1(A)>0$. A configuration without infected vertices stays without infected vertices, so $T>t$ implies that some vertex is infected at time $t$. The [persistence bound](fast-extinction-of-the-markovian-network-sirs-epidemic.md) therefore gives $\mathbb P(T>t)\le\min\{1,Ne^{-\kappa t}\}$. Integrating over $t\ge 0$ and splitting the integral at $t^\ast=(\log N)/\kappa$ gives $\mathbb E\,T\le(\log N)/\kappa+1/\kappa$.

## Sources

- Stefania Ottaviano and Stefano Bonaccorsi, "Some aspects of the Markovian SIRS epidemic on networks and its mean-field approximation", arXiv:1912.11287 (2019), Section 2 (The Exact Model), corollary on the mean hitting time of the final set, <https://doi.org/10.48550/arXiv.1912.11287>.
