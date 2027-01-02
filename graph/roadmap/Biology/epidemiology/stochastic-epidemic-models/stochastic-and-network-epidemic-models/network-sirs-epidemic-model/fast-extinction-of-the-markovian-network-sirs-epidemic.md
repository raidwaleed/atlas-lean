# Persistence bound for the Markovian network SIRS epidemic

Let $G$ be a finite connected simple graph on $N$ vertices with adjacency matrix $A=(a_{ij})$, and let $\lambda_1(A)$ be the spectral radius of $A$, the largest modulus of its eigenvalues. Let $\beta,\delta,\gamma\ge 0$. In the Markovian SIRS epidemic on $G$ without vaccination, each vertex is susceptible ($S$), infected ($I$) or recovered ($R$), and the configuration $X(t)=(X_1(t),\dots,X_N(t))$ is a continuous-time Markov chain on $\{S,I,R\}^N$ in which one vertex changes its state at a time:

- a susceptible vertex $i$ becomes infected at rate $\beta\sum_ja_{ij}\mathbf 1\{X_j=I\}$;
- an infected vertex recovers at rate $\delta$;
- a recovered vertex becomes susceptible again at rate $\gamma$.

Then, for every initial configuration $X(0)$ and every $t\ge 0$,

$$\mathbb P\Big(\sum_i\mathbf 1\{X_i(t)=I\}>0\Big)\le\sqrt{N\sum_i\mathbf 1\{X_i(0)=I\}}\;e^{(\beta\lambda_1(A)-\delta)t}.$$

See [Mean extinction time of the Markovian network SIRS epidemic](mean-extinction-time-of-the-markovian-network-sirs-epidemic.md) for the case $\beta\lambda_1(A)<\delta$, [Absorption bound for the Markovian network SIRS epidemic](absorption-bound-for-the-markovian-network-sirs-epidemic.md) for the probability that some vertex is not susceptible when $\beta\lambda_1(A)<\delta$ and $-\gamma$ is not an eigenvalue of $\beta A-\delta I$, and [Fast die-out, survival probability](../../sis-extinction-times-on-finite-graphs/prob-ne-empty-le.md) for the SIS epidemic on a finite connected simple graph with recovery rate $1$ and infection rate $\beta>0$ such that $\beta\lambda_1(A)<1$.

## Proof sketch

The marginal infection probabilities $P_i(t)=\mathbb P(X_i(t)=I)$ satisfy

$$\dot P_i=\beta\sum_ja_{ij}\,\mathbb P(X_i=S,\,X_j=I)-\delta P_i\le\big((\beta A-\delta I)P\big)_i .$$

The off-diagonal entries of $\beta A-\delta I$ are nonnegative, so $P(t)\le e^{t(\beta A-\delta I)}P(0)$ componentwise. By a union bound, the probability that some vertex is infected at time $t$ is at most $\sum_iP_i(t)$. The matrix $A$ is symmetric and $\lambda_1(A)$ is its largest eigenvalue, so $e^{t(\beta A-\delta I)}$ has Euclidean operator norm $e^{(\beta\lambda_1(A)-\delta)t}$. The Cauchy–Schwarz inequality gives the bound, since the squared Euclidean norm of $P(0)$ is the number of vertices infected at time $0$.

## Sources

- Stefania Ottaviano and Stefano Bonaccorsi, "Some aspects of the Markovian SIRS epidemic on networks and its mean-field approximation", arXiv:1912.11287 (2019), Section 2 (The Exact Model), proposition bounding the persistence probability, <https://doi.org/10.48550/arXiv.1912.11287>.
