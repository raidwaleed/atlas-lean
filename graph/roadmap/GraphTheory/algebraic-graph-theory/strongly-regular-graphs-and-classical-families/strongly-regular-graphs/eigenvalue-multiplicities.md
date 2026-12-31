# Eigenvalue multiplicities of a strongly regular graph and their integrality

Let $G$ be a finite simple graph that is strongly regular with parameters $(n, k, \ell, \mu)$: it has $n$ vertices, every vertex has degree $k$, any two adjacent vertices have exactly $\ell$ common neighbours, and any two distinct nonadjacent vertices have exactly $\mu$ common neighbours. Suppose that $G$ is connected and not complete. Put

$$\Delta = (\ell - \mu)^2 + 4 (k - \mu), \qquad \theta = \frac{\ell - \mu + \sqrt{\Delta}}{2}, \qquad \tau = \frac{\ell - \mu - \sqrt{\Delta}}{2}.$$

Then $\Delta > 0$, and the adjacency matrix of $G$ has exactly three distinct eigenvalues: $k$ with multiplicity $1$, and $\theta$ and $\tau$ with the multiplicities

$$m_\theta = \frac12 \Bigl( n - 1 - \frac{2 k + (n - 1)(\ell - \mu)}{\sqrt{\Delta}} \Bigr), \qquad m_\tau = \frac12 \Bigl( n - 1 + \frac{2 k + (n - 1)(\ell - \mu)}{\sqrt{\Delta}} \Bigr).$$

In particular these two numbers are positive integers. Moreover, $\Delta$ is the square of an integer or $(n, k, \ell, \mu) = (4 \mu + 1, \, 2 \mu, \, \mu - 1, \, \mu)$.

## Expansion

As $G$ is connected, the eigenvalue $k$ has multiplicity $1$. Every other eigenvalue is a root of $x^2 = (\ell - \mu) x + (k - \mu)$, so it is $\theta$ or $\tau$, and both occur, since a connected graph with at most two distinct eigenvalues is complete. Counted with multiplicities there are $n$ eigenvalues, and their sum is the trace of the adjacency matrix, which is $0$. So $m_\theta + m_\tau = n - 1$ and $k + m_\theta \theta + m_\tau \tau = 0$, and these two equations give the formulas. If the integer $\Delta$ is not a square, then $\sqrt{\Delta}$ is irrational. As $m_\tau - m_\theta$ is an integer, $2 k + (n - 1)(\ell - \mu) = 0$ in this case. From $0 < k < n - 1$ it follows that $\mu - \ell = 1$ and $n = 2 k + 1$, and the count $k (k - \ell - 1) = (n - k - 1) \mu$ gives $k = 2 \mu$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the book of Brouwer and Haemers for the multiplicities of the eigenvalues of a strongly regular graph and the case of irrational eigenvalues, compare the statement with it and give the place.

## Depends on

- [The vertex-by-vertex matrix of adjacency indicators](../../adjacency-matrices-of-simple-graphs/the-vertex-by-vertex-matrix-of-adjacency-indicat.md)

## Proof depends on

- [Non-principal eigenvalues of a connected non-complete strongly regular graph](srg-nonprincipal-eigenvalue-quadratic.md)

## Sources

- A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Springer, 2012 (not read; unverified).
- C. Godsil and G. Royle, *Algebraic Graph Theory*, Graduate Texts in Mathematics 207, Springer, 2001 (not read; unverified).
