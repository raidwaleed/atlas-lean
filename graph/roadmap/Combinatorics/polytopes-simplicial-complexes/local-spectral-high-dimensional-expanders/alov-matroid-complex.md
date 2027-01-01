# Matroid independence complexes are 0-local spectral expanders

Let $M$ be a matroid of rank $r \ge 1$ on a finite ground set and let $X_M$ be its independence complex, the pure $(r-1)$-dimensional complex whose top faces are the bases of $M$, weighted uniformly on bases. Then every link of every face of dimension at most $r-3$ in $X_M$ has nonpositive second eigenvalue, that is, $X_M$ is a one-sided $0$-local spectral expander. Consequently, the down-up walk on bases (the bases-exchange walk) has spectral gap at least $1/r$ and mixes in time $O(r \log(r\, |B(M)|))$ from any start, which yields a fully polynomial randomized approximation scheme for the number of bases of any matroid given by an independence oracle and proves the Mihail–Vazirani conjecture that the graph of the bases polytope of every matroid has edge expansion at least $1$.

## Proof sketch

Links of an independence complex are independence complexes of contractions, with the induced weights. The edge weights of the link of a face $\tau$ of dimension at most $r-3$ are proportional to the numbers of bases that contain $\tau$ and the edge. These numbers are the off-diagonal entries of the Hessian at $(1,\dots,1)$ of the bases generating polynomial of the contraction by $\tau$, whose diagonal is $0$. Matroid bases generating polynomials are completely log-concave, so this Hessian has at most one positive eigenvalue, and normalizing it to the walk keeps this number. For $r = 1$ the spectral gap is $1$. For $r \ge 2$ it then follows directly from the Alev–Lau product, or from that product after the [trickling-down argument](oppenheim-trickle-down.md) with $\lambda = 0$, which for $r \ge 3$ carries the bound $0$ from the links of the $(r-3)$-dimensional faces to the links of all faces of smaller dimension, and approximate counting follows from rapid mixing by the standard self-reducibility argument.

## Depends on

- [Local spectral expanders (one-sided and two-sided)](local-spectral-expander.md)
- [Up-down and down-up random walks on a weighted complex](up-down-walks.md)
- [Link of a face in a weighted complex](link-of-face.md)

## Proof depends on

- [Alev–Lau local-to-global bound for the down-up walk](alev-lau-local-to-global.md)
- [Oppenheim's trickling-down theorem for spectral gaps](oppenheim-trickle-down.md), for the second way to the spectral gap

## Sources

- N. Anari, K. Liu, S. Oveis Gharan, C. Vinzant, "Log-concave polynomials II: high-dimensional walks and an FPRAS for counting bases of a matroid", STOC (2019); Annals of Mathematics 199 (2024), arXiv:1811.01816.
- V. L. Alev, L. C. Lau, "Improved analysis of higher order random walks and applications", STOC (2020), arXiv:2001.02827.
