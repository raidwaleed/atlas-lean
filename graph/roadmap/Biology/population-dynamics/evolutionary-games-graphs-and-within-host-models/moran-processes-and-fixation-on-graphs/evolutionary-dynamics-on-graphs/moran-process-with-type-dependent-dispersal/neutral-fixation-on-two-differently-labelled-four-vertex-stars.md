# Neutral fixation on two differently labelled four-vertex stars

On the sites $1, 2, 3, 4$, let $G_A$ be the star with centre $1$, in which $1$ is adjacent to $2$, $3$ and $4$, and let $G_B$ be the star with centre $2$, in which $2$ is adjacent to $1$, $3$ and $4$; neither graph has any other edge. The two graphs are isomorphic, and the [neutral fixation probability on two dispersal graphs](neutral-fixation-probability-on-two-dispersal-graphs.md) of a single mutant at a uniformly random site, with a common positive rate, is

$$\rho(G_A, G_B) = \frac{63}{208} > \frac14 = \rho(G_A, G_A).$$

## Depends on

- [Neutral fixation probability on two dispersal graphs](neutral-fixation-probability-on-two-dispersal-graphs.md)

## Proof depends on

- [Dirichlet equation for absorption probabilities](../../../../../../Probability/markov-chains/stationary-laws-reversibility-and-absorption-in-finite-chains/finite-markov-chains/dirichlet-equation-for-absorption-probabilities.md)
- [Neutral fixation probability of the birth-death Moran process on a connected graph](../../moran-fixation-on-undirected-graphs/fixation-prob-one.md)

## Proof sketch

For $\rho(G_A, G_B)$, the probabilities $\rho_S$ that mutants take over from the $14$ sets $S$ other than $\varnothing$ and the full set solve a system of $14$ linear equations with rational coefficients. Its solution gives the average of $\rho_{\{v\}}$ over the four sites. The value of $\rho(G_A, G_A)$ is the case of a single graph.

## Sources

- J. Tkadlec, K. Kaveh, K. Chatterjee, M. A. Nowak, "Evolutionary dynamics of mutants that modify population structure", Journal of the Royal Society Interface (2023), <https://doi.org/10.1098/rsif.2023.0355> (PMC10684346).
