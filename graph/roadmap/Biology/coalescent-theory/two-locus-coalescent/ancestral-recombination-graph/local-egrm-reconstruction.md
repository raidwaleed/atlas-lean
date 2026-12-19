# Tree reconstruction and power of the local eGRM test

Link et al. compared two inputs to the same association procedure: the true
simulated trees and trees inferred by Relate from array-like data. For the
latter they retained 20% of variants with minor allele frequency at least
1%. In each case they computed local eGRMs and used them in the REML test,
treating the input trees as known. The descendant sets and branch lengths
used in the matrix therefore came from the supplied trees, not from an
average over possible reconstructions.

For each tree type and testing window size, they calibrated the cutoff with
300 null replicates, choosing it so that 5% of replicates had at least one
significant result. In power simulations they counted replicates with a
significant window. They report lower power with trees estimated from the
array than with true trees. This comparison concerns detection in those
simulations; the authors leave the effect of reconstruction errors on local
heritability estimates and their standard errors for further study.

## Depends on

- [Genealogy estimation by Relate](relate.md)
- [Local eGRM for a genomic window](local-egrm.md)
- [Variance-component test for a local eGRM](local-egrm-test.md)

## Sources

- V. Link et al., [*Tree-based QTL mapping with expected local genetic relatedness matrices*](https://edgepopgen.github.io/edgelab/pdf/Link_Schraiber_etal_AJHG_2023.pdf), American Journal of Human Genetics 110 (2023), pp. 2079–2082 (local eGRM, simulation methods and Fig. 2) and p. 2087 (discussion of ARG estimation error).
