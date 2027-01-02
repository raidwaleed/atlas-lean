# Added mutant dispersal edges can lower the neutral fixation probability

On the sites $0, 1, \dots, 5$, let $G$ be the graph with the edges $\{0,1\}$, $\{1,2\}$, $\{2,3\}$, $\{3,4\}$, $\{4,0\}$ of a cycle and the pendant edge $\{0,5\}$, so that $0$ is the vertex of degree $3$. Let $G'$ be the graph obtained from $G$ by adding the edges $\{0,2\}$ and $\{0,3\}$, so that $0$ is adjacent to all other sites. With residents dispersing on the complete graph $K_6$, the [neutral fixation probabilities on two dispersal graphs](neutral-fixation-probability-on-two-dispersal-graphs.md) of a single mutant at a uniformly random site, with a common positive rate, satisfy

$$\rho(G', K_6) < \rho(G, K_6).$$

## Depends on

- [Neutral fixation probability on two dispersal graphs](neutral-fixation-probability-on-two-dispersal-graphs.md)

## Proof depends on

- [Dirichlet equation for absorption probabilities](../../../../../../Probability/markov-chains/stationary-laws-reversibility-and-absorption-in-finite-chains/finite-markov-chains/dirichlet-equation-for-absorption-probabilities.md)

## Remarks

The source's claims beyond the statement above. All $112$ connected graphs on six vertices, up to isomorphism, are enumerated as mutant graphs against residents on $K_6$.

## Proof sketch

For each of the two mutant graphs, the probabilities that mutants take over from the $62$ sets of sites other than $\varnothing$ and the full set solve a system of $62$ linear equations with rational coefficients. Solving both systems exactly gives $\rho(G', K_6) \approx 0.0647$ and $\rho(G, K_6) \approx 0.0715$.

## Sources

- J. Tkadlec, K. Kaveh, K. Chatterjee, M. A. Nowak, "Evolutionary dynamics of mutants that modify population structure", Journal of the Royal Society Interface (2023), <https://doi.org/10.1098/rsif.2023.0355> (PMC10684346).
