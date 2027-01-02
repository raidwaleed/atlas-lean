# Observation of one trial of the diffusion model

**Definition.** Let $(C, T)$ be the [two-boundary Wiener diffusion decision
process](wiener-diffusion-decision-process.md)
with parameters $(v, a, z, s)$, driven by the Brownian motion $W$, and let $U$ be a
nondecision time: a random variable with $U \ge 0$ almost surely and $U$ independent of $W$.
The *observation* of one trial of the diffusion model is the pair

$$
(C, \mathrm{RT}), \qquad \mathrm{RT} = T + U,
$$

of the choice $C$ and the [response time](diffusion-model-response-time.md) $\mathrm{RT}$. Here $C$
is the upper or the lower boundary if $T < \infty$, and $C$ is undefined if $T = \infty$. As on
that page, $\mathrm{RT} = \infty$ if $T = \infty$, and $U$ is replaced by $0$ on the event $U < 0$.

## Sources

- R. Ratcliff and G. McKoon, "The diffusion decision model: Theory and data for
  two-choice decision tasks", *Neural Computation* 20(4) (2008) 873–922,
  Section 2 and Figure 1 (bottom panel: encoding time $u$, decision time $d$,
  response output time $w$). Open author
  manuscript: PubMed Central [full text](https://pmc.ncbi.nlm.nih.gov/articles/PMC2474742/).
