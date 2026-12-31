# Classification, clustering and mixtures: core results

Assigning observations to known classes, finding groups when the classes are unknown, and modelling a population as a mixture of several: rules, their errors, and what the data identify.

Mathematics Subject Classification (MSC2020): 62H30.

## Depends on

- [Linear discriminant analysis](gaussian-discriminant-analysis/posterior-eq-softmax.md)

## Proof depends on

None.

## Expansion

These items of the list have a page; see there for the statement and its hypotheses:

- Yakowitz–Spragins theorem: finite mixtures are identifiable exactly when the component laws are linearly independent: [Identifiability of finite mixtures](../unsupervised-learning/mixture-models-em-and-tensor-methods/identifiability-of-finite-mixtures.md)
- Identifiability of finite Gaussian mixtures: [Identifiability of finite mixtures](../unsupervised-learning/mixture-models-em-and-tensor-methods/identifiability-of-finite-mixtures.md)
- Unbounded likelihood for a nonempty sample in a normal mixture with at least two components and free means and variances: [Unbounded likelihood for a nonempty sample in a normal mixture with at least two components and free means and variances](../unsupervised-learning/mixture-models-em-and-tensor-methods/unbounded-likelihood-of-a-normal-mixture.md)
- Pollard's theorem on the consistency of $k$-means centres: [Pollard's strong consistency of k-means clustering](../unsupervised-learning/k-means-and-clustering-guarantees/strong-consistency-of-k-means.md)
- Hartigan's cluster tree of a density and the consistency of its sample version: [Consistency and rates for cluster tree estimation via robust single linkage](../unsupervised-learning/density-and-hierarchical-clustering/consistent-cluster-tree-estimation.md) and [Hartigan's consistency of single linkage for high-density clusters](../unsupervised-learning/density-and-hierarchical-clustering/hartigan-single-linkage-fractional-consistency.md); the first treats the estimation from a sample, and the second defines the high-density clusters, which form the tree when they are ordered by inclusion

A good expansion replaces this node by pages that each state one result and cite the source they follow. At least these are still missing, in this order:

1. Pollard's theorem on the limit law of $k$-means centres; a part, a special case or a related result is on [Pollard's strong consistency of k-means clustering](../unsupervised-learning/k-means-and-clustering-guarantees/strong-consistency-of-k-means.md)
2. Lance–Williams recurrence for agglomerative clustering, with Ward and average linkage as cases; a part, a special case or a related result is on [Merging two clusters averages their rows](../../../Biology/phylogenetics/splits-and-quartets/splits-compatibility-ultrametrics-and-upgma/avg-dist-union-left.md) and on [Lance–Williams recurrence for Ward's merging cost](../unsupervised-learning/k-means-and-clustering-guarantees/lance-williams-recurrence-for-ward-merging-cost.md)
3. Misclassification rate of linear discriminant analysis when the dimension grows with the sample; a part, a special case or a related result is on [Bickel-Levina: the independence rule beats Fisher's LDA in high dimensions](bayes-decision-and-discriminant-analysis/bickel-levina-independence-rule-high-dimensions.md)
4. Exact recovery of planted clusters by a semidefinite relaxation of $k$-means

Search the graph for each of them first, and link a page that states it. Before you remove this node, compare the folder with a graduate textbook or a survey of the subject, and leave a node for each part of the subject that has no page.

## Related topics

- [k-means clustering](../unsupervised-learning/k-means-clustering/README.md)
- [Single-linkage hierarchical clustering](../unsupervised-learning/single-linkage-hierarchical-clustering/README.md)
- [Mixture models](../bayesian-inference-and-sampling/mixture-models/README.md)
- [Unsupervised learning and matrix factorization](../unsupervised-learning/README.md)
- [Logistic regression and support vector machines](../supervised-learning/logistic-regression-and-support-vector-machines/README.md)

## Sources

- Associate Editors of Mathematical Reviews and zbMATH, [*MSC2020-Mathematics Subject Classification System*](https://msc2020.org/MSC_2020.pdf), 2020, code 62H30, for the scope of the subject.
