# Penalized criterion for change points and mixture size

For one chromosome, let $\ell(m,w)$ be real numbers, the fitted log-likelihoods for each number $m\ge0$ of mixture components and each finite set $w$ of change points, which are nonnegative integers. Let $D_m\ge0$ be integers, the dimension of the model of one region with $m$ components, and let $\lambda\in\mathbb R$ be a penalty coefficient. The penalized criterion is

$$\mathrm{crit}_\lambda(m,w)=-\ell(m,w)+\lambda\,(|w|+1)\,D_m,$$

where $|w|$ is the number of change points.

See [Selection of change points and mixture size](selection-of-change-points-and-mixture-size.md) for its minimizers.

## Remarks

A set $w$ of change points inside the chromosome cuts it into $|w|+1$ regions, so $(|w|+1)D_m$ is the dimension of the whole model. For a chromosome with $L\ge1$ SNPs and $\lambda=\tfrac12\ln L$ one has $\mathrm{crit}_\lambda(m,w)=-\bigl(\ell(m,w)-\tfrac12(|w|+1)D_m\ln L\bigr)$, so that minimizing the criterion means maximizing the Bayesian information criterion on the scale of the log-likelihood. The coefficient $\lambda$ may also be calibrated from the data, for instance by a sliding-window form of the dimension-jump method. This is not part of the definition.

## Sources

- J. Xiao, W. Zhu, J. Guo, "Large-scale multiple testing in genome-wide association studies via region-specific hidden Markov models", *BMC Bioinformatics* 14 (2013), Methods: Equation (1) and Algorithms 1–2 (adaptive criterion-based partitioning), <https://doi.org/10.1186/1471-2105-14-282>, PMCID PMC3850654.
