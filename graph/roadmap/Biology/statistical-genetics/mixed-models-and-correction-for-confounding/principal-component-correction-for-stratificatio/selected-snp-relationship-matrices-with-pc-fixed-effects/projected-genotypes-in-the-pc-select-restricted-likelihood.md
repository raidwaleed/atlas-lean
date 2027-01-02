# Projection of the selected genotypes in the PC-Select restricted likelihood

Let $C$ be a real $N \times M$ genotype matrix and $k \geq 0$ an integer. Let $X$ be the matrix whose columns are the top $k$ [axes of variation](../axes.md) of $C$ (all $N$ axes if $k \geq N$), let $V \subseteq \mathbb R^N$ be the [span of these axes](../top-axes-span.md), and let $\Pi$ be the orthogonal projection of $\mathbb R^N$ onto the orthogonal complement $V^\perp$. Let $Z$ be the $N \times s$ matrix formed by $s$ selected columns of [Patterson's normalized genotype matrix](../normalized-genotype.md) of $C$, and put

$$K = \frac1s Z Z^{\mathsf T}, \qquad K_\perp = \frac1s (\Pi Z)(\Pi Z)^{\mathsf T},$$

both read as $0$ if $s = 0$. Let $B$ be a real matrix with $N$ columns such that $BX = 0$.

For a real $N \times N$ matrix $W$ and $y \in \mathbb R^N$ let $\ell_B(W; y)$ be the [restricted log-likelihood](../../../../../Probability/linear-models-multivariate/ordinary-least-squares/restricted-residual-maximum-likelihood-error-con/reml-log-lik.md): the logarithm of the density formula of $N(0, B W B^{\mathsf T})$ at $By$, read as $0$ if $\det(B W B^{\mathsf T}) \leq 0$. Let $P_B(W) = B^{\mathsf T} (B W B^{\mathsf T})^{-1} B$ be the [REML projection matrix](../../../greml-and-haseman-elston-estimation-of-snp-herit/reml-proj.md), read as $0$ if $B W B^{\mathsf T}$ is singular.

Then for all real numbers $\theta_1$ and $\theta_2$ and every $y \in \mathbb R^N$:

1. $\ell_B(\theta_1 K + \theta_2 I;\, y) = \ell_B(\theta_1 K_\perp + \theta_2 I;\, \Pi y)$.
2. $P_B(\theta_1 K + \theta_2 I) = P_B(\theta_1 K_\perp + \theta_2 I)$.
3. $K_\perp v = 0$ for every $v \in V$.

See [PC-Select fit of a linear mixed model](pc-select-fit-of-a-linear-mixed-model.md) for the mixed model whose variance components are estimated with this likelihood; an error contrast $B$ of $X$ satisfies $BX = 0$. See [Selecting a genetic relationship matrix with principal components as fixed effects](selecting-a-genetic-relationship-matrix-with-principal-components-as-fixed-effects.md) for the method.

## Sources

- derived here, for the PC-Select method of G. Tucker, A. L. Price and B. Berger, "Improving the power of GWAS and avoiding confounding from population stratification with PC-Select", Genetics 197 (2014), 1045–1049, <https://doi.org/10.1534/genetics.114.164285>, PMCID PMC4096359.
