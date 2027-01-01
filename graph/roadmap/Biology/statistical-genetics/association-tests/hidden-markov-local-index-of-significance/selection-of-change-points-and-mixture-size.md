# Selection of change points and mixture size

For one chromosome, let fitted log-likelihoods $\ell(m,w)$, dimensions $D_m$ and a penalty coefficient $\lambda\in\mathbb R$ be given, with [penalized criterion](penalized-criterion-for-change-points-and-mixture-size.md) $\mathrm{crit}_\lambda(m,w)$. Let $\mathcal M$ be a finite set of candidate numbers of components and $B$ a finite set of candidate change points, for instance haplotype-block boundaries. A pair $(m,w)$ is called selected when $m\in\mathcal M$, $w\subseteq B$ and

$$\mathrm{crit}_\lambda(m,w)\le\mathrm{crit}_\lambda(m',w')\qquad\text{for all }m'\in\mathcal M\text{ and all }w'\subseteq B.$$

See [Region-specific pooled LIS procedure](region-specific-pooled-lis-procedure.md) for the procedure that starts from given regions and given numbers of components.

## Remarks

If $\mathcal M$ is not empty, a selected pair exists, because there are only finitely many candidates; it need not be unique. The choice $w=\varnothing$, a chromosome without change points, is always allowed. Suppose that, for a fixed $m$, the number $\ell(m,w)$ is a sum of one term for each region of the partition given by $w$, the term depending on the two end points of its region only. Then a minimizer over $w\subseteq B$ can be found by dynamic programming over the position of the last change point. This is not part of the definition.

## Sources

- J. Xiao, W. Zhu, J. Guo, "Large-scale multiple testing in genome-wide association studies via region-specific hidden Markov models", *BMC Bioinformatics* 14 (2013), Methods: Equation (1) and Algorithms 1–2 (adaptive criterion-based partitioning), <https://doi.org/10.1186/1471-2105-14-282>, PMCID PMC3850654.
