# Pairwise and K-pairwise maximum entropy models of spiking patterns

Record which of $N$ neurons spike in a time bin as a pattern $\sigma = (\sigma_1, \dots, \sigma_N) \in \{0, 1\}^N$, with $\sigma_i = 1$ exactly when neuron $i$ spikes, and write $K(\sigma) = \sum_i \sigma_i$ for the number of neurons that spike. For real fields $h_i$ on the neurons, real couplings $J_{ij}$ on the pairs of neurons $i < j$, each pair counted once, and a real potential $V : \{0, \dots, N\} \to \mathbb{R}$ on the counts, the *K-pairwise law* gives each pattern the probability

$$P_{K2}(\sigma) = \frac{1}{Z}\, e^{-E(\sigma)}, \qquad -E(\sigma) = \sum_{i} h_i \sigma_i + \sum_{i < j} J_{ij}\, \sigma_i \sigma_j + V\big(K(\sigma)\big), \qquad Z = \sum_{\sigma \in \{0,1\}^N} e^{-E(\sigma)}.$$

## Remarks

The source's claims beyond the statement above.

The paper uses $\pm1$ spins (p. 3). Here $V=0$ gives the pairwise model (Eq. (19), p. 6), the general potential gives the K-pairwise model (Eq. (20), p. 8), and the $K=0$ mass is the probability of silence (p. 13). This definition does not assert existence or uniqueness of fitted parameters (compare Eqs. (1)–(4), p. 3).

**Maximum entropy principle** (Eqs. (1)–(4), p. 3). Let $f_1, \dots, f_M$ be functions of $\sigma$ whose empirical means $\langle f_\mu \rangle_{\mathrm{data}}$ are measured. Among all distributions on $\{0,1\}^N$ with $\langle f_\mu \rangle_P = \langle f_\mu \rangle_{\mathrm{data}}$ for all $\mu$, the one of maximal entropy (when the constraints are satisfiable by a distribution of full support) is

$$P(\sigma) = \frac{1}{Z}\, e^{-E(\sigma)}, \qquad E(\sigma) = -\sum_{\mu=1}^{M} g_\mu f_\mu(\sigma), \qquad Z = \sum_{\sigma} e^{-E(\sigma)},$$

with couplings $g_\mu$ chosen to match the moments. Maximizing the likelihood is equivalent to matching the moments. The fitted law is unique. The couplings are unique and $\log Z$ is strictly convex if $1, f_1, \ldots, f_M$ are linearly independent as functions; redundant statistics such as the full set of count indicators need not give unique couplings.

**Pairwise model** (Eq. (19), p. 6). Constraining the firing probabilities $\langle \sigma_i \rangle$ and pairwise moments $\langle \sigma_i \sigma_j \rangle$ gives the Ising-type model

$$P_2(\sigma) = \frac{1}{Z}\exp\Big(\sum_{i} h_i \sigma_i + \frac12 \sum_{i \ne j} J_{ij}\, \sigma_i \sigma_j\Big),$$

where $J_{ji} = J_{ij}$, so that each pair counts once, as in the law above.

**K-pairwise model** (Eq. (20), p. 8). When the firing probabilities, the pairwise moments and the distribution of the population count $K(\sigma)$ are feasible together with full support, adding the constraint that the count distribution match the data, $P(K = k)$ for $k = 0, \dots, N$, adds the global potential and gives the law $P_{K2}$ above, with $V$ chosen to reproduce the observed synchrony distribution. This adds only about $N$ parameters to the roughly $N^2/2$ of the pairwise model, and reproduces in particular the probability of the all-silent pattern exactly.

**Effective field** (Eqs. (25)–(26), p. 10). In both models the conditional spiking probability of one neuron given the others is logistic in an effective field:

$$P(\sigma_i = 1 \mid \sigma_{-i}) = \frac{1}{1 + e^{-h^{\mathrm{eff}}_i}}, \qquad h^{\mathrm{eff}}_i = E(\sigma_{-i}, \sigma_i = 0) - E(\sigma_{-i}, \sigma_i = 1),$$

which for the pairwise model is $h_i + \sum_{j \ne i} J_{ij}\sigma_j$ and for the K-pairwise model additionally contains $V(K_{-i} + 1) - V(K_{-i})$, $K_{-i} = \sum_{j \ne i}\sigma_j$.

**Reasons and data.** The Gibbs form follows from Lagrange multipliers: maximizing $-\sum_\sigma P\log P$ subject to normalization and the moment constraints gives $\log P(\sigma) = \text{const} + \sum_\mu g_\mu f_\mu(\sigma)$. The Hessian of $\log Z$ is the covariance matrix of the statistics: its quadratic form at $c$ is the variance of $\sum_\mu c_\mu f_\mu$. Since the Gibbs law has full support, this is positive for every nonzero $c$ exactly under the independence condition above. The effective field formula is the ratio $P(\sigma_i = 1, \sigma_{-i}) / P(\sigma_i = 0, \sigma_{-i}) = e^{h^{\mathrm{eff}}_i}$, in which $Z$ cancels. For recordings of up to 120 salamander retinal ganglion cells responding to natural movies, pairwise models captured most of the structure for small groups but, for 40 or more neurons, misestimated the probability of many simultaneous spikes; the K-pairwise model fixed this and predicted held-out statistics such as triplet correlations and the distribution of pattern energies, and the effective-field relation was confirmed on held-out data.

## Sources

- G. Tkačik, O. Marre, D. Amodei, E. Schneidman, W. Bialek, M. J. Berry II, "Searching for collective behavior in a large network of sensory neurons", *PLoS Computational Biology* 10(1) (2014), e1003408, <https://doi.org/10.1371/journal.pcbi.1003408> (PMC3879139): Eqs. (1)–(4) (maximum entropy construction, p. 3), Eq. (19) (pairwise model, p. 6), Eq. (20) (K-pairwise model, p. 8), Eqs. (25)–(26) (effective field, p. 10) and p. 13 (the silent pattern).
