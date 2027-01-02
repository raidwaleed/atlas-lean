# False discovery rate of the region-specific pooled LIS procedure with the true parameters

Let finitely many regions $r$ be given, with $n_r\ge1$ SNPs, chromosomes $c(r)$, numbers $m_c$ of components and parameters $\Psi_r$ of [regional two-state hidden Markov models](regional-two-state-hidden-markov-model-for-z-values.md) with $m_{c(r)}$ components, as for the [region-specific pooled LIS procedure](region-specific-pooled-lis-procedure.md). On a probability space let $\theta_r$, with values in $\{0,1\}^{n_r}$, be the hidden states and $Z_r$, with values in $\mathbb R^{n_r}$, the z-values of region $r$. Suppose that

- the pairs $(\theta_r,Z_r)$ for the different regions are independent;
- in each region $r$ the states form a Markov chain with the initial probabilities and the transition matrix of the model with parameters $\Psi_r$, and, given $\theta_r$, the z-values of the region are independent, each with the emission density of its state.

Let $\alpha\ge0$, and apply the region-specific pooled LIS procedure at level $\alpha$ to the z-values $(Z_r)_r$, with the same parameters $\Psi_r$. Let $R$ be the random set of the SNPs whose hypotheses are rejected and $\mathcal N$ the random set of the SNPs with hidden state $0$. Then

$$\mathbb E\left[\frac{|R\cap\mathcal N|}{\max(|R|,1)}\right]\le\alpha.$$

See [Posterior null probabilities from one region and from all regions](posterior-null-probabilities-from-one-region-and-from-all-regions.md) for the meaning of the pooled values.

## Remarks

The left side is the expected [false discovery proportion](../../../../Probability/hypothesis-testing/multiple-testing/valid-p-values-and-false-discovery-proportion/false-discovery-proportion.md), the global false discovery rate of the procedure. The theorem does not cover change points or numbers $m_c$ that are selected from the data, or estimates in place of the true parameters. Pooling all regions before the thresholding spends one error budget on the smallest LIS values of all regions, instead of fixing a level for each region. Region-specific parameters can accommodate different patterns of linkage disequilibrium and signal along a chromosome, which a single hidden Markov model for the whole chromosome can average out. This is not part of the formal statement.

## Proof sketch

Each local index of significance is the conditional probability, given all z-values, that its SNP has hidden state $0$. So the running mean $\tfrac1i\sum_{j\le i}\mathrm{LIS}_{(j)}$ is the conditional expectation of the false discovery proportion when the first $i$ hypotheses are rejected, and the procedure keeps it at most $\alpha$. This is the theorem that [the sorted-prefix rejection set controls the false discovery rate](../../../../Probability/hypothesis-testing/multiple-testing/sorted-prefix-rejection/integral-false-discovery-proportion-sort.md).

## Sources

- J. Xiao, W. Zhu, J. Guo, "Large-scale multiple testing in genome-wide association studies via region-specific hidden Markov models", *BMC Bioinformatics* 14 (2013), Methods: pooled FDR control procedure (Steps 1–3) and Theorem 1, <https://doi.org/10.1186/1471-2105-14-282>, PMCID PMC3850654.
