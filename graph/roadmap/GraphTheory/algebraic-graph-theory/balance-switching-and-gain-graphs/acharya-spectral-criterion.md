# Acharya's spectral criterion for balance of a signed graph

Let $G$ be a finite simple graph with vertex set $V$ and edge set $E$, and let $\sigma \colon E \to \{1, -1\}$ be a function. The signed graph $(G, \sigma)$ is *balanced* if, for every cycle of $G$, the product of the values of $\sigma$ on the edges of the cycle is $1$. Let $A$ be the adjacency matrix of $G$, and let $A_\sigma$ be the real symmetric matrix with rows and columns indexed by $V$ whose entry at $(u, v)$ is $\sigma(uv)$ if $uv \in E$, and $0$ otherwise.

Then $(G, \sigma)$ is balanced if and only if $A_\sigma$ and $A$ have the same eigenvalues with the same multiplicities.

## Expansion

If $(G, \sigma)$ is balanced, Harary's theorem gives a function $\zeta \colon V \to \{1, -1\}$ with $\sigma(uv) = \zeta(u) \zeta(v)$ for every edge $uv$. With the diagonal matrix $D$ of $\zeta$ this says $A_\sigma = D A D^{-1}$, so the two matrices are similar. Conversely, let the eigenvalues agree. Then $A_\sigma^\ell$ and $A^\ell$ have the same trace for every $\ell \ge 1$. The trace of $A^\ell$ is the number of all sequences $(v_0, v_1, \dots, v_\ell)$ of vertices with $v_\ell = v_0$ in which consecutive vertices are adjacent, that is, of the closed walks of length $\ell$, counted for every starting vertex and in both directions. The trace of $A_\sigma^\ell$ is the sum over the same walks of the products of the values of $\sigma$ along the walk, which are $1$ or $-1$. So all these products are $1$. Every cycle of length $\ell$ is such a closed walk. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the article of Acharya for the spectral criterion for cycle balance, compare the class of graphs or networks and the statement with it and give the place.

## Depends on

- [The vertex-by-vertex matrix of adjacency indicators](../adjacency-matrices-of-simple-graphs/the-vertex-by-vertex-matrix-of-adjacency-indicat.md)

## Proof depends on

- [Trace of a matrix power $A^n$, $n \ge 1$, as a sum over closed walks](../part-02/walks-and-powers-of-the-adjacency-matrix/trace-pow-eq-sum-prod-cyclic.md)

- [Harary's balance theorem](../../social-networks/balance-of-signed-graphs/exists-side-iff-forall-is-cycle-even.md)

## Sources

- B. D. Acharya, "Spectral criterion for cycle balance in networks", *Journal of Graph Theory* 4 (1980), 1–11 (not read; unverified).
