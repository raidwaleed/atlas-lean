# Variance-component test for a local eGRM

Let $y\in\mathbb R^n$ record a quantitative trait for $n$ individuals and
let $X\in\mathbb R^{n\times k}$ contain their fixed covariates, with
coefficients $\beta\in\mathbb R^k$. For a candidate genomic window $W$,
use its $n\times n$ local eGRM $A_W$ in the model

$$
y\mid\beta,\sigma_a^2,\sigma_e^2
\sim \mathcal N\!\left(X\beta,\ \sigma_a^2 A_W+\sigma_e^2 I_n\right).
$$

Here $I_n$ is the identity, $\sigma_a^2\ge 0$ is the local genetic variance
component and $\sigma_e^2\ge 0$ is the environmental noise variance.

Fit the variance components by restricted maximum likelihood (REML). The
test for a quantitative trait locus in $W$ compares $H_0:\sigma_a^2=0$
against $H_1:\sigma_a^2>0$. Link et al. use the local random-effect test
in GCTA 1.94.1, with at most 500 iterations. A window is called associated
when its test is significant at the chosen cutoff.

## Depends on

- [Local eGRM for a genomic window](local-egrm.md)
- [GREML phenotype law](../../../statistical-genetics/greml-and-haseman-elston-estimation-of-snp-herit/is-gremllaw.md)
- [Restricted log-likelihood of an error contrast](../../../../Probability/linear-models-multivariate/ordinary-least-squares/restricted-residual-maximum-likelihood-error-con/reml-log-lik.md)

## Sources

- V. Link et al., [*Tree-based QTL mapping with expected local genetic relatedness matrices*](https://edgepopgen.github.io/edgelab/pdf/Link_Schraiber_etal_AJHG_2023.pdf), American Journal of Human Genetics 110 (2023), Fig. 1A, pp. 2079–2081, Eq. (2), the local REML test and the significance cutoffs.
