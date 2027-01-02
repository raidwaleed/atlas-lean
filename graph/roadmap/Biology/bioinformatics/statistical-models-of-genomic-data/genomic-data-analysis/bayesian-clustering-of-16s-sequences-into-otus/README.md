# Bayesian clustering of 16S rRNA sequences into OTUs

The CROP model clusters marker-gene sequences by a Gaussian mixture on their pairwise dissimilarities $D$ (in percent), with an unknown number $k$ of clusters. The center of cluster $j$ is one of the observed sequences, and its spread is a standard deviation $\sigma_j$. Its posterior is explored by a [birth–death sampler](birth-death-sampler.md), and the maximum-posterior state after burn-in defines the operational taxonomic units (OTUs). The kernel, the mixture density, the priors and the posterior for a given number of clusters are in the folder on [OTU clustering by sequence-center mixtures](../../../networks-gene-sets-and-microbial-communities/otu-clustering-by-sequence-center-mixtures/README.md).

Replacing a Euclidean mean by a medoid-like center sequence lets a Gaussian likelihood act on alignment distances, which have no vector-space mean; the spread $\sigma_j$ then absorbs both sequencing errors and true within-OTU variation, so OTUs need not be separated by a hard threshold. About $95\%$ of a Gaussian's mass lies within $2\sigma$ of its center, so capping $\sigma$ at $1.5$ keeps most members of a cluster within about $3\%$ of its center, which is how the variance bounds translate into the conventional species-level threshold. The birth–death sampler varies $k$ without a fixed number of clusters, unlike hierarchical clustering whose result depends on the linkage rule and cutoff. For speed, densities with $D \ge 15\%$ are set to zero, clusters are processed in blocks of 100–1000 sequences, and centers are updated only when a birth occurs.

- [State](state.md)
- [Sampler State](sampler-state.md)
- [Parameters](parameters.md)
- [Valid](valid.md)
- [Joint Posterior](joint-posterior.md)
- [Conditional Labels](conditional-labels.md)
- [Augmented Posterior](augmented-posterior.md)
- [Reference Measure](reference-measure.md)
- [Posterior Score](posterior-score.md)
- [Assigned Density](assigned-density.md)
- [Is Birth At](is-birth-at.md)
- [Is Move](is-move.md)
- [Otu State](otu-state.md)
- [Is Sampler](is-sampler.md)
- [CROP distance-based Gaussian mixture with sequence centers and birth–death sampling](birth-death-sampler.md)

## Sources

- Hao X, Jiang R, Chen T. Clustering 16S rRNA for OTU prediction: a method of unsupervised Bayesian clustering. *Bioinformatics* 27:611–618 (2011), Methods, "Gaussian mixture model", "The birth–death process" and "Prior setting". DOI <https://doi.org/10.1093/bioinformatics/btq725>. PMCID PMC3042185.
- Stephens M. Bayesian analysis of mixture models with an unknown number of components: an alternative to reversible jump methods. *Annals of Statistics* 28:40–74 (2000). DOI <https://doi.org/10.1214/aos/1016120364>.
