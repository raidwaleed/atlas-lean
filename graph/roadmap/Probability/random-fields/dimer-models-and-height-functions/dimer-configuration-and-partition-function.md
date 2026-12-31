# Dimer configuration and partition function on a finite weighted graph

Let $G=(V,E)$ be a finite simple graph with real edge weights $\mathrm{wt}:E\to\mathbb R$. A **dimer configuration** (or **perfect matching**) of $G$ is a subgraph $M$ of $G$ that contains every vertex of $G$ and in which every vertex has exactly one neighbour. Write $e\in M$ when $e$ is an edge of $M$, and write $\mathcal M(G)$ for the finite set of all dimer configurations of $G$.

The **dimer partition function** of $(G,\mathrm{wt})$ is

$$
Z(G,\mathrm{wt})=\sum_{M\in\mathcal M(G)}\ \prod_{e\in M}\mathrm{wt}(e).
$$

When all weights are positive and $\mathcal M(G)\ne\emptyset$, so that [$Z(G,\mathrm{wt})>0$](positivity-of-the-dimer-partition-function.md), the **Boltzmann dimer probability measure** on $\mathcal M(G)$ gives each $M\in\mathcal M(G)$ the probability

$$
\mathbb P_{G,\mathrm{wt}}(M)=\frac{1}{Z(G,\mathrm{wt})}\prod_{e\in M}\mathrm{wt}(e).
$$

See [Dimer configurations as edge sets](dimer-configurations-as-edge-sets.md) for the description by sets $M\subseteq E$. See [Dimer partition function with unit weights](dimer-partition-function-with-unit-weights.md) and [Boltzmann dimer measure with unit weights](boltzmann-dimer-measure-with-unit-weights.md) for the case $\mathrm{wt}\equiv1$.

## Remarks

If $|V|$ is odd, then $\mathcal M(G)=\emptyset$ and $Z(G,\mathrm{wt})=0$, because a dimer configuration pairs off the vertices. If $V=\emptyset$, the empty subgraph is the only dimer configuration and $Z(G,\mathrm{wt})=1$, the empty product. This is not part of the definition.

## Sources

- P. W. Kasteleyn, *The statistics of dimers on a lattice: I. The number of dimer arrangements on a quadratic lattice*, Physica 27 (1961), 1209–1225, [ScienceDirect](https://doi.org/10.1016/0031-8914(61)90063-5), Section 2.
- R. Kenyon, *Lectures on dimers*, in *Statistical Mechanics*, IAS/Park City Math. Ser. 16, Amer. Math. Soc. (2009), 191–230, [AMS](https://doi.org/10.1090/pcms/016/04), Section 2.
