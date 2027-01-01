# Absorption bound for the Markovian network SIRS epidemic

Let $G$ be a finite connected simple graph on $N$ vertices with adjacency matrix $A=(a_{ij})$, and let $\lambda_1(A)$ be the spectral radius of $A$, the largest modulus of its eigenvalues. Consider the Markovian SIRS epidemic on $G$ without vaccination, with rates $\beta,\delta,\gamma\ge 0$: a continuous-time Markov chain $X(t)=(X_1(t),\dots,X_N(t))$ on $\{S,I,R\}^N$ in which a susceptible vertex $i$ becomes infected at rate $\beta\sum_ja_{ij}\mathbf 1\{X_j=I\}$, an infected vertex recovers at rate $\delta$, and a recovered vertex becomes susceptible again at rate $\gamma$.

Suppose that $\beta\lambda_1(A)<\delta$ and that $-\gamma$ is not an eigenvalue of $\beta A-\delta I$. Then there is a constant $C>0$, which depends only on $G$, $\beta$, $\delta$ and $\gamma$, such that, for every initial configuration $X(0)$ and every $t\ge 0$,

$$\mathbb P\big(X(t)\ne(S,\dots,S)\big)\le C\sqrt{N\sum_i\mathbf 1\{X_i(0)\in\{I,R\}\}}\;e^{\max\{\beta\lambda_1(A)-\delta,\,-\gamma\}\,t}.$$

See [Persistence bound for the Markovian network SIRS epidemic](fast-extinction-of-the-markovian-network-sirs-epidemic.md) for the probability that some vertex is infected.

## Proof sketch

Put $M=\beta A-\delta I$, $P_i(t)=\mathbb P(X_i(t)=I)$ and $Q_i(t)=\mathbb P(X_i(t)=R)$. As for the [persistence bound](fast-extinction-of-the-markovian-network-sirs-epidemic.md), $P(t)\le e^{tM}P(0)$ componentwise. The recovered vertices satisfy $\dot Q=\delta P-\gamma Q$, so

$$Q(t)\le e^{-\gamma t}Q(0)+\delta\int_0^te^{-\gamma(t-s)}e^{sM}P(0)\,ds .$$

In an orthonormal basis of eigenvectors of the symmetric matrix $M$, the integral multiplies the component of $P(0)$ for the eigenvalue $\kappa$ by $(e^{\kappa t}-e^{-\gamma t})/(\kappa+\gamma)$. Here $\kappa+\gamma\ne 0$ and $\kappa\le\beta\lambda_1(A)-\delta$, so the Euclidean norms of $P(t)$ and $Q(t)$ are at most a constant times $e^{\max\{\beta\lambda_1(A)-\delta,\,-\gamma\}t}$ times the norm of the vector with the entries $\mathbf 1\{X_i(0)\in\{I,R\}\}$. The probability that some vertex is not susceptible at time $t$ is at most $\sum_i(P_i(t)+Q_i(t))$, and the Cauchy–Schwarz inequality gives the bound.

## Sources

- Stefania Ottaviano and Stefano Bonaccorsi, "Some aspects of the Markovian SIRS epidemic on networks and its mean-field approximation", arXiv:1912.11287 (2019), Section 2 (The Exact Model), proposition on the time to the absorbing state, <https://doi.org/10.48550/arXiv.1912.11287>.
