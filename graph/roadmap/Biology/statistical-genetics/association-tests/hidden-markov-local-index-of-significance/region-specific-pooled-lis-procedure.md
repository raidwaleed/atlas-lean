# Region-specific pooled LIS procedure

Let finitely many regions $r$ be given, each on a chromosome $c(r)$ and with $n_r\ge1$ SNPs. For each chromosome $c$ let $m_c$ be a number of components, and for each region $r$ let $\Psi_r$ be the parameters of a [regional two-state hidden Markov model](regional-two-state-hidden-markov-model-for-z-values.md) with $m_{c(r)}$ components. Number the $L=\sum_rn_r$ SNPs of all regions by $1,\dots,L$ in some fixed way. The data are the vectors $z_r\in\mathbb R^{n_r}$ of the z-values of the regions, and $\alpha$ is a real number, the level. The procedure (RSPLIS) is the following.

1. For SNP $j$, which is SNP $l$ of region $r$, say, let $\mathrm{LIS}_j=\mathrm{LIS}_l(z_r)$ be its [local index of significance](local-index-of-significance-in-a-regional-hidden-markov-model.md) in the regional model with parameters $\Psi_r$.
2. Order the $L$ values of all regions and chromosomes, $\mathrm{LIS}_{(1)}\le\dots\le\mathrm{LIS}_{(L)}$, equal values in the order of the numbers of their SNPs, and let $H_{(1)},\dots,H_{(L)}$ be the corresponding hypotheses, $H_j$ being the hypothesis that SNP $j$ is not associated.
3. Reject $H_{(1)},\dots,H_{(k)}$, where $k$ is the largest $i\in\{1,\dots,L\}$ with $\tfrac1i\sum_{j=1}^i\mathrm{LIS}_{(j)}\le\alpha$, and reject nothing if there is no such $i$.

See [False discovery rate of the region-specific pooled LIS procedure with the true parameters](fdr-control-of-the-pooled-lis-procedure-with-the-true-parameters.md) for its false discovery rate, and [Penalized criterion for change points and mixture size](penalized-criterion-for-change-points-and-mixture-size.md) and [Selection of change points and mixture size](selection-of-change-points-and-mixture-size.md) for a choice of the regions and of the numbers $m_c$ from data.

## Remarks

Steps 2 and 3 are the [sorted-prefix rejection rule](../../../../Probability/hypothesis-testing/multiple-testing/sorted-prefix-rejection/sorted-prefix-rejections.md) applied to the $L$ pooled values. In practice the parameters $\Psi_r$ can be estimates, for instance from the EM algorithm; the definition allows any parameters. Region-specific parameters allow different transition probabilities and different emission densities in different regions of a chromosome, while a single homogeneous hidden Markov model uses the same ones throughout the chromosome. The values of all regions are pooled before the thresholding, with one level for all of them instead of one for each region: when the pooled rejection set is nonempty, the mean of all rejected values is at most $\alpha$, but the rejected values of one region can have a mean above $\alpha$. This is not part of the definition.

## Sources

- J. Xiao, W. Zhu, J. Guo, "Large-scale multiple testing in genome-wide association studies via region-specific hidden Markov models", *BMC Bioinformatics* 14 (2013), Methods: region-specific multi-HMM, Equation (1) and Algorithms 1–2 (adaptive criterion-based partitioning), pooled FDR control procedure (Steps 1–3) and Theorem 1, <https://doi.org/10.1186/1471-2105-14-282>, PMCID PMC3850654.
