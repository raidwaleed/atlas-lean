# Posterior null probabilities from one region and from all regions

Let finitely many regions $r$ be given, with $n_r\ge1$ SNPs, chromosomes $c(r)$, numbers $m_c$ of components and parameters $\Psi_r$ of [regional two-state hidden Markov models](regional-two-state-hidden-markov-model-for-z-values.md) with $m_{c(r)}$ components, as for the [region-specific pooled LIS procedure](region-specific-pooled-lis-procedure.md). On a probability space let $\theta_r$, with values in $\{0,1\}^{n_r}$, be the hidden states and $Z_r$, with values in $\mathbb R^{n_r}$, the z-values of region $r$. Suppose that

- the pairs $(\theta_r,Z_r)$ for the different regions are independent;
- in each region $r$ the states form a Markov chain with the initial probabilities and the transition matrix of the model with parameters $\Psi_r$, and, given $\theta_r$, the z-values of the region are independent, each with the emission density of its state.

Let $\mathrm{LIS}_l(Z_r)$ be the [local index of significance](local-index-of-significance-in-a-regional-hidden-markov-model.md) of SNP $l$ of region $r$, computed with the same parameters $\Psi_r$, and let $\theta_{r,l}$ be the hidden state of this SNP. Then, almost surely,

$$P(\theta_{r,l}=0\mid Z_r)=\mathrm{LIS}_l(Z_r)=P\bigl(\theta_{r,l}=0\mid (Z_{r'})_{r'}\bigr),$$

where the last conditional probability is given the z-values of all regions.

See [False discovery rate of the region-specific pooled LIS procedure with the true parameters](fdr-control-of-the-pooled-lis-procedure-with-the-true-parameters.md) for a result about the pooled values.

## Sources

- J. Xiao, W. Zhu, J. Guo, "Large-scale multiple testing in genome-wide association studies via region-specific hidden Markov models", *BMC Bioinformatics* 14 (2013), Methods: region-specific multi-HMM and pooled FDR control procedure (Step 1), <https://doi.org/10.1186/1471-2105-14-282>, PMCID PMC3850654.
