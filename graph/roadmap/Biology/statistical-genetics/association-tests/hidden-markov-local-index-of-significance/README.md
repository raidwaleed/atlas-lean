# Hidden Markov local index of significance

When association signals cluster along the genome, SNP-level hypotheses can be modelled as hidden states of a Markov chain observed through z-values. The local index of significance (LIS), the posterior probability that a hypothesis is null given all observations, ranks the SNPs. A step-up rule on the ranked LIS values controls the false discovery rate at every level $\alpha\ge0$ when the values are computed with the true parameters of the model. In the theory of such rules for one long chain with known parameters, the rule also has asymptotically the smallest false non-discovery rate among the rules that are based on the same z-values and have, for every number of SNPs, the same bound on the false discovery rate. There both rates are marginal rates, that is, quotients of expected numbers, the level is nonnegative and below the stationary probability of the state not associated, the chain is stationary and ergodic, and the number of SNPs tends to infinity. The pages of this folder do not prove this.

- [Regional two-state hidden Markov model for z-values](regional-two-state-hidden-markov-model-for-z-values.md)
- [Local index of significance in a regional hidden Markov model](local-index-of-significance-in-a-regional-hidden-markov-model.md)
- [Region-specific pooled LIS procedure](region-specific-pooled-lis-procedure.md)
- [Posterior null probabilities from one region and from all regions](posterior-null-probabilities-from-one-region-and-from-all-regions.md)
- [False discovery rate of the region-specific pooled LIS procedure with the true parameters](fdr-control-of-the-pooled-lis-procedure-with-the-true-parameters.md)
- [Penalized criterion for change points and mixture size](penalized-criterion-for-change-points-and-mixture-size.md)
- [Selection of change points and mixture size](selection-of-change-points-and-mixture-size.md)
- [Replicated LIS under a Cartesian hidden Markov model](replicated-lis-under-a-cartesian-hidden-markov-model.md)
