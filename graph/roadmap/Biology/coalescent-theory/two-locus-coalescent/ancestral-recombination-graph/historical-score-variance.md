# Variance of the reconstructed polygenic score at independent loci

Fix a time $t$ before the present. For the $k$ biallelic loci of the diploid
score, take the additive effects $\beta_i$ as known constants. Suppose the
contributing loci are independent, with each frequency estimate
$\widehat p_i(t)$ computed from its own locus, so the estimates are
independent $[0,1]$-valued random variables.

Then the sampling variance of the historical score estimator is

$$
\operatorname{Var}\!\left[\widehat Z(t)\right]
=\operatorname{Var}\!\left[2\sum_{i=1}^k\beta_i\widehat p_i(t)\right]
=4\sum_{i=1}^k\beta_i^2\operatorname{Var}\!\left[\widehat p_i(t)\right].
$$

## Depends on

- [Historical mean polygenic score from marginal trees](historical-polygenic-score.md)

## Proof depends on

- [Variance of a finite sum](../../../../Probability/moments/variances-and-covariances/variance-of-a-finite-sum/variance-sum.md)
- [Zero covariance under independence](../../../../Probability/moments/variances-and-covariances/covariance-of-random-variables/covariance-correlation-eq-zero-of-indep.md)
- [Variance of an affine image](../../../../Probability/statistical-estimation/item-response-and-measurement-models/item-response-models/scales-of-measurement/variance-const-mul-add-const.md)

## Sources

- M. D. Edge and G. Coop, [*Reconstructing the History of Polygenic Scores Using Coalescent Trees*](https://edgepopgen.github.io/edgelab/pdf/reconstruct.pdf), Genetics 211 (2019), pp. 236–237, fixed effects in Eq. (1) and the estimator and variance in Eqs. (2)–(3).
