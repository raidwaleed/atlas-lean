# Neutral fixation probability on two dispersal graphs

Let $G_A$ and $G_B$ be two connected undirected simple graphs on the same finite set $V$ of $N$ sites, and let $P$ be the matrix of the [Moran process on two dispersal graphs](moran-process-on-two-dispersal-graphs.md) for a common real rate $r_A = r_B = r$. For a set $S$ of sites holding mutants put $\rho_S = \lim_{n \to \infty} P^n(S, V)$, and define

$$\rho(G_A, G_B) = \frac1N \sum_{v \in V} \rho_{\{v\}}.$$

For $r \ne 0$, $\rho_S$ is the [fixation probability](../fixation-prob-from.md) from $S$, and $\rho(G_A, G_B)$ is the **neutral fixation probability** of a single mutant at a uniformly random site.

For a common positive rate, see [Neutral fixation probability of the birth-death Moran process on a connected graph](../../moran-fixation-on-undirected-graphs/fixation-prob-one.md) for the process with $G_A = G_B$, [The complete dispersal graph is locally optimal](the-complete-dispersal-graph-is-locally-optimal.md) for values on both sides of $1/N$, [Neutral fixation on two differently labelled four-vertex stars](neutral-fixation-on-two-differently-labelled-four-vertex-stars.md) for two isomorphic graphs, [Added mutant dispersal edges can lower the neutral fixation probability](added-mutant-dispersal-edges-can-lower-the-neutral-fixation-probability.md) for a mutant graph with edges added to it, and [Neutral fixation on two cubic mutant graphs on six sites](neutral-fixation-on-two-cubic-mutant-graphs-on-six-sites.md) for two mutant graphs of the same degree.

## Remarks

For $r \ne 0$ each parent has probability $1/N$, so $P$ is the matrix for $r = 1$, and the limits $\rho_S$ are the probabilities of reaching $V$. In particular $\rho(G_A, G_B)$ is the same for all $r \ne 0$. For $r = 0$, $P = 0$ and every limit is $0$.

If $G_A = G_B = G$, $N \ge 2$ and $r \ne 0$, then $\rho_{\{v\}} = \deg_G(v)^{-1} / \sum_{u \in V} \deg_G(u)^{-1}$, the reproductive value of the site $v$. These values add up to $1$, so $\rho(G, G) = 1/N$. This is the baseline that a difference in dispersal perturbs.

The value can also lie below $1/N$ for two graphs that are isomorphic but not identical: for the two labelled cycles $1,2,3,4$ and $1,3,2,4$ on four sites, with $r \ne 0$, it is $5/22 < 1/4$. The remarks up to this point are not part of the formal statement.

The source's claims beyond the statement above. In the small graphs they compared, Tkadlec et al. (2023, [Section 2.3](https://pmc.ncbi.nlm.nih.gov/articles/PMC10684346/#s2c)) found that mutants tended to fix more often on dispersal graphs with higher edge counts. With a complete graph for residents, this is also the usual pattern for $\rho(G_A,K_N)$, but adding edges can reverse it ([Section 3.3](https://pmc.ncbi.nlm.nih.gov/articles/PMC10684346/#s3c)). A heuristic for the usual pattern, for a common positive rate: in a given state, let a mutant have $d$ neighbours in $G_A$, $m\ge1$ of them mutants. If this mutant reproduces, its offspring replaces a fellow mutant with probability $m/d$; after one new edge of $G_A$ from it to a resident this probability is $m/(d+1)$. Among regular graphs $G_A$ with the same degree, $\rho(G_A, K_N)$ can differ, so the single-graph isothermal theorem of Lieberman, Hauert and Nowak (2005) does not extend to this two-graph setting ([Section 3.5](https://pmc.ncbi.nlm.nih.gov/articles/PMC10684346/#s3e), reference [12] in Tkadlec et al.).

## Sources

- J. Tkadlec, K. Kaveh, K. Chatterjee, M. A. Nowak, "Evolutionary dynamics of mutants that modify population structure", Journal of the Royal Society Interface (2023), <https://doi.org/10.1098/rsif.2023.0355> (PMC10684346).
