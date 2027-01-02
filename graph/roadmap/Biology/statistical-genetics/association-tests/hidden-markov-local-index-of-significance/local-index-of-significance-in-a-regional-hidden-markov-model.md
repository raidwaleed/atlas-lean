# Local index of significance in a regional hidden Markov model

Let $\Psi$ be the parameters of a [regional two-state hidden Markov model](regional-two-state-hidden-markov-model-for-z-values.md), and let $z=(z_1,\dots,z_n)\in\mathbb R^n$ be the z-values of the $n\ge1$ SNPs of a region. For $1\le l\le n$ the local index of significance of SNP $l$ is the [smoothed weight](../../../../ComputerScience/machine-learning/probabilistic-graphical-models/hidden-markov-models/smoothed.md) of the state $0$ at $l$ given $z$,

$$\mathrm{LIS}_l(z)=\frac{\alpha_l(0)\,\beta_l(0)}{\mathcal L(z)},$$

where $\alpha_l(0)$ and $\beta_l(0)$ are the forward and the backward variable of the state $0$ at SNP $l$ and $\mathcal L(z)$ is the [likelihood](../../../../ComputerScience/machine-learning/probabilistic-graphical-models/hidden-markov-models/likelihood.md) of $z$ in the model. The likelihood is positive, because both emission densities are positive everywhere and the probabilities of the state paths sum to $1$.

See [Region-specific pooled LIS procedure](region-specific-pooled-lis-procedure.md) for a rejection rule built on these values.

## Remarks

If the hidden states $\theta_1,\dots,\theta_n$ and the z-values $Z_1,\dots,Z_n$ follow the model with parameters $\Psi$, then $\mathrm{LIS}_l(Z)$ is a version of the conditional probability $P(\theta_l=0\mid Z_1,\dots,Z_n)$ that SNP $l$ is not associated. This is not part of the definition.

## Sources

- J. Xiao, W. Zhu, J. Guo, "Large-scale multiple testing in genome-wide association studies via region-specific hidden Markov models", *BMC Bioinformatics* 14 (2013), Methods: region-specific multi-HMM and pooled FDR control procedure (Step 1), <https://doi.org/10.1186/1471-2105-14-282>, PMCID PMC3850654.
