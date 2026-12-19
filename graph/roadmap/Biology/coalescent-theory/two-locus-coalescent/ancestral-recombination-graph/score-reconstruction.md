# Tree reconstruction and uncertainty in historical scores

Edge and Coop compared three ways of reconstructing a mean polygenic score.
For each locus they read either the fraction of lineages carrying the allele,
the time between coalescences within each allele type, or the counts of
lineages of each type at grid times. They compared scores computed from the
simulated trees with scores computed from trees inferred by RENT+ from the
simulated haplotypes.

Their bias and mean squared error comparison used 100 unlinked loci per
trial. They used the true trees in 1,000 trials and reconstructed trees in
100 of those trials. Under neutrality the reconstructed trees gave noisier
score estimates. During directional selection the proportion-of-lineages
method showed substantial bias even with the true trees; the other two
methods showed less bias. The authors also report worse performance with
reconstructed trees under selection.

The approximate standard errors used for the score intervals accounted for
coalescent variation but not tree reconstruction error. Under neutrality,
the nominal 95% intervals based on RENT+ trees attained that coverage only
near the present and covered too seldom further back. These comparisons
measure the performance of the scores and their intervals, not a separate
error bound for each locus.

## Depends on

- [Historical mean polygenic score from marginal trees](historical-polygenic-score.md)
- [Variance of the reconstructed polygenic score at independent loci](historical-score-variance.md)

## Sources

- M. D. Edge and G. Coop, [*Reconstructing the History of Polygenic Scores Using Coalescent Trees*](https://edgepopgen.github.io/edgelab/pdf/reconstruct.pdf), Genetics 211 (2019), Fig. 2, pp. 241–243 (simulation results and Figs. 4–5), p. 246 (limitations of the variance estimates) and Appendix E (simulated trees and RENT+).
