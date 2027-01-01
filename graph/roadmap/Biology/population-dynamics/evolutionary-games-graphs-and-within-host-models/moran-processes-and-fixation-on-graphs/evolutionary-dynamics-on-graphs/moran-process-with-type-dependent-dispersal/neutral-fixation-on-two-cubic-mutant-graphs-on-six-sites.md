# Neutral fixation on two cubic mutant graphs on six sites

On the sites $0, 1, \dots, 5$, let $G$ be the triangular prism, with the edges $\{0,1\}$, $\{1,2\}$, $\{0,2\}$, $\{3,4\}$, $\{4,5\}$, $\{3,5\}$ of two triangles and the edges $\{0,3\}$, $\{1,4\}$, $\{2,5\}$ between them. Let $K_{3,3}$ be the complete bipartite graph in which each of the sites $0, 1, 2$ is adjacent to each of the sites $3, 4, 5$. Both graphs are connected and $3$-regular. With residents dispersing on the complete graph $K_6$, the [neutral fixation probabilities on two dispersal graphs](neutral-fixation-probability-on-two-dispersal-graphs.md) of a single mutant at a uniformly random site, with a common positive rate, satisfy

$$\rho(G, K_6) < \rho(K_{3,3}, K_6).$$

So among connected regular mutant graphs of the same degree the value of $\rho(\cdot, K_N)$ can differ.

## Depends on

- [Neutral fixation probability on two dispersal graphs](neutral-fixation-probability-on-two-dispersal-graphs.md)

## Proof depends on

- [Dirichlet equation for absorption probabilities](../../../../../../Probability/markov-chains/stationary-laws-reversibility-and-absorption-in-finite-chains/finite-markov-chains/dirichlet-equation-for-absorption-probabilities.md)

## Proof sketch

For each of the two mutant graphs, the probabilities that mutants take over from the $62$ sets of sites other than $\varnothing$ and the full set solve a system of $62$ linear equations with rational coefficients. Solving both systems exactly gives $\rho(G, K_6) = \frac{2782443875}{20773262994} \approx 0.1339$ and $\rho(K_{3,3}, K_6) = \frac{11125}{77781} \approx 0.1430$. The two graphs and these values are derived here; that regular graphs of the same degree can differ is a claim of the source.

## Sources

- J. Tkadlec, K. Kaveh, K. Chatterjee, M. A. Nowak, "Evolutionary dynamics of mutants that modify population structure", Journal of the Royal Society Interface (2023), Section 3.5, <https://doi.org/10.1098/rsif.2023.0355> (PMC10684346).
