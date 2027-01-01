# Almost sure extinction of the SIRS epidemic on a finite graph with positive recovery rate

Let $G$ be a finite connected simple graph on $N$ vertices with adjacency matrix $A=(a_{ij})$, and let $\beta,\gamma,\sigma\ge 0$ and $\delta>0$. In the Markovian SIRS epidemic on $G$ with vaccination rate $\sigma$, each vertex is susceptible ($S$), infected ($I$) or recovered ($R$), and the configuration $X(t)=(X_1(t),\dots,X_N(t))$ is a continuous-time Markov chain on $\{S,I,R\}^N$ in which one vertex changes its state at a time:

- a susceptible vertex $i$ becomes infected at rate $\beta\sum_ja_{ij}\mathbf 1\{X_j=I\}$;
- an infected vertex recovers at rate $\delta$;
- a recovered vertex becomes susceptible again at rate $\gamma$;
- a susceptible vertex is vaccinated, that is, moves to $R$, at rate $\sigma$.

Then, for every initial configuration, the chain almost surely enters the set of configurations without infected vertices in finite time:

$$\mathbb P\big(\inf\{t\ge 0:\ X_i(t)\ne I\text{ for every vertex }i\}<\infty\big)=1.$$

See [Mean extinction time of the Markovian network SIRS epidemic](mean-extinction-time-of-the-markovian-network-sirs-epidemic.md) for a bound on the mean of this time when $\sigma=0$ and $\beta\lambda_1(A)<\delta$, where $\lambda_1(A)$ is the spectral radius of $A$, and [Infection-free configurations of the network SIRS epidemic](infection-free-configurations-of-the-network-sirs-epidemic.md) for the fact that the chain does not leave this set.

## Sources

- Stefania Ottaviano and Stefano Bonaccorsi, "Some aspects of the Markovian SIRS epidemic on networks and its mean-field approximation", arXiv:1912.11287 (2019), Section 2 (The Exact Model), <https://doi.org/10.48550/arXiv.1912.11287>.
