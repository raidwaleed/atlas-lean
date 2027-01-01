# PC-Select fit of a linear mixed model

Let $C$ be the real $N \times M$ genotype matrix of $N$ individuals at $M$ markers, let $y \in \mathbb R^N$ be their phenotypes, let $k \geq 0$ be an integer, the number of principal components, and let $j_1, \dots, j_s$ be selected background SNPs, that is, columns of $C$. These data give two matrices.

- The columns of $X$ are the top $k$ [axes of variation](../axes.md) of $C$ (all $N$ axes if $k \geq N$), its top $k$ principal components. So $X$ has $\min(k, N)$ columns.
- The columns of $Z$ are the columns $j_1, \dots, j_s$ of [Patterson's normalized genotype matrix](../normalized-genotype.md) of $C$, and $K = \frac1s Z Z^{\mathsf T}$ is the [genetic relationship matrix](../../../greml-and-haseman-elston-estimation-of-snp-herit/grm.md) (GRM) of the selected SNPs, with $K = 0$ if $s = 0$.

Let $B$ be an [error contrast](../../../../../Probability/linear-models-multivariate/ordinary-least-squares/restricted-residual-maximum-likelihood-error-con/is-error-contrast.md) of $X$: a real matrix with $N - \min(k, N)$ rows and $N$ columns such that $BX = 0$ and $B B^{\mathsf T}$ is invertible. For real numbers $\theta_1 \geq 0$ and $\theta_2 > 0$ let $\ell(\theta_1, \theta_2)$ be the [restricted log-likelihood](../../../../../Probability/linear-models-multivariate/ordinary-least-squares/restricted-residual-maximum-likelihood-error-con/reml-log-lik.md), the logarithm of the density of the normal law $N\bigl(0,\, B(\theta_1 K + \theta_2 I)B^{\mathsf T}\bigr)$ at the point $By$.

The linear mixed model

$$y = X\beta + g + e, \qquad g \sim N(0, \sigma_g^2 K), \qquad e \sim N(0, \sigma_e^2 I),$$

with $\sigma_g^2 \geq 0$ and $\sigma_e^2 > 0$, is called a PC-Select fit to $y$ when

$$\ell(\sigma_g^2, \sigma_e^2) \geq \ell(\theta_1, \theta_2) \qquad \text{for all } \theta_1 \geq 0 \text{ and } \theta_2 > 0 .$$

So the principal components enter the model as fixed effects, the selected SNPs enter it through the covariance of the random effect $g$, and the two variance components are estimated by restricted maximum likelihood.

See [Projection of the selected genotypes in the PC-Select restricted likelihood](projected-genotypes-in-the-pc-select-restricted-likelihood.md) for the restricted likelihood, which depends on the selected genotypes only through their projections orthogonal to the components.

See [Selecting a genetic relationship matrix with principal components as fixed effects](selecting-a-genetic-relationship-matrix-with-principal-components-as-fixed-effects.md) for the method PC-Select, which also chooses the number of components and the SNPs.

## Sources

- G. Tucker, A. L. Price and B. Berger, "Improving the power of GWAS and avoiding confounding from population stratification with PC-Select", Genetics 197 (2014), 1045–1049, Tables 1–2 and Figure 1, <https://doi.org/10.1534/genetics.114.164285>, PMCID PMC4096359.
