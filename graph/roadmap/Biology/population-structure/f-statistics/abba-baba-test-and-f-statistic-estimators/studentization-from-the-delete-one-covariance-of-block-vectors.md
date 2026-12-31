# Studentization from the delete-one covariance of block vectors

Let $Z_b=(U_b,V_b)^{\mathsf T}$, $b\ge 1$, be independent, identically distributed real
block vectors on a probability space with square-integrable coordinates, mean
$(N,D)^{\mathsf T}$ and covariance matrix $\Sigma$. Assume $D\ne 0$. The coordinates of
one block may be dependent. In the [f₄ ratio](pointwise-consistency-and-the-delta-law-for-the-f4-ratio.md)
application, $N,D$ are the two population statistics and $B$ below counts blocks.

For $B\ge 2$, give each block equal weight and put

$$
\bar Z_B=\frac1B\sum_{b=1}^B Z_b=(\hat N_B,\hat D_B)^{\mathsf T},\qquad
\bar Z_{(-b)}=\frac{1}{B-1}\sum_{j\ne b,\ 1\le j\le B} Z_j.
$$

The delete-one covariance of the **vector mean** uses the deviations
$\bar Z_{(-b)}-\bar Z_B=-(Z_b-\bar Z_B)/(B-1)$ and satisfies

$$
\begin{aligned}
J_B&=\frac{B-1}{B}\sum_{b=1}^B
(\bar Z_{(-b)}-\bar Z_B)(\bar Z_{(-b)}-\bar Z_B)^{\mathsf T}\\
&=\frac1{B(B-1)}\sum_{b=1}^B (Z_b-\bar Z_B)(Z_b-\bar Z_B)^{\mathsf T}.
\end{aligned}
$$

Thus $BJ_B$ is the sample covariance with divisor $B-1$. Its entries are

$$
(BJ_B)_{ij}=\frac B{B-1}\left(\frac1B\sum_{b=1}^B Z_{b,i}Z_{b,j}
-\bar Z_{B,i}\bar Z_{B,j}\right)\qquad(i,j\in\{1,2\}).
$$

It is unbiased for $\Sigma$ and converges to $\Sigma$ almost surely.
In particular $\mathbb E J_B=\Sigma/B$.

Set $r=N/D$ and $v=(1/D,-N/D^2)$. When $\hat D_B\ne 0$, set
$\hat r_B=\hat N_B/\hat D_B$ and $\hat v_B=(1/\hat D_B,-\hat N_B/\hat D_B^2)$;
otherwise set the ratio and the row vector to zero. Then $\hat r_B\to r$ almost surely and

$$
\begin{aligned}
\sqrt B(\hat r_B-r)&\Rightarrow\mathcal N(0,\sigma^2),\qquad \sigma^2=v\Sigma v^{\mathsf T},\\
\hat\sigma_B^2&=\hat v_B(BJ_B)\hat v_B^{\mathsf T}\longrightarrow\sigma^2
\quad\text{almost surely}.
\end{aligned}
$$

If $\sigma^2 > 0$, then $\Pr(\hat\sigma_B^2=0)\to 0$ and

$$
\frac{\sqrt B(\hat r_B-r)}{\sqrt{\hat\sigma_B^2}}\Rightarrow\mathcal N(0,1),
$$

with the statistic defined as zero when the estimated variance vanishes. This scalar
condition does not require $\Sigma$ to be positive definite.

The deletion is not applied to the nonlinear ratio. Unequal weights and arbitrary
dependence between blocks are not covered. For linked loci, a joint central limit theorem
and consistency of the chosen covariance estimator require separate justification.

## Depends on

- [Pointwise consistency and the delta law for the f₄ ratio](pointwise-consistency-and-the-delta-law-for-the-f4-ratio.md)
- [Independent random variables](../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)
- [Equality in distribution on possibly different measure spaces](../../../../Probability/foundations/identically-distributed-random-variables/equality-in-distribution-on-possibly-different-m.md)
- [Mean of block vectors](../../../../Probability/statistical-estimation/bootstrap-and-the-mallows-metric/jackknife-covariance-estimation/mean.md)
- [Leave-one-out mean of block vectors](../../../../Probability/statistical-estimation/bootstrap-and-the-mallows-metric/jackknife-covariance-estimation/loo-mean.md)
- [Unbiased sample covariance matrix](../../../../Probability/linear-models-multivariate/principal-component-analysis/sample-cov.md)
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md), with $p=2$ for each coordinate
- [Delete-one jackknife covariance](../../../../Probability/statistical-estimation/bootstrap-and-the-mallows-metric/jackknife-covariance-estimation/jack-cov.md)

## Proof depends on

- [Leave-one-out deviations of block means](../../../../Probability/statistical-estimation/bootstrap-and-the-mallows-metric/jackknife-covariance-estimation/loo-mean-sub-mean.md)
- [Jackknife covariance as a scaled sample covariance](../../../../Probability/statistical-estimation/bootstrap-and-the-mallows-metric/jackknife-covariance-estimation/jack-cov-eq.md)
- [Entries of the scaled jackknife covariance](../../../../Probability/statistical-estimation/bootstrap-and-the-mallows-metric/jackknife-covariance-estimation/card-smul-jack-cov-apply.md)
- [Strong consistency of the scaled block jackknife covariance](../../../../Probability/statistical-estimation/bootstrap-and-the-mallows-metric/jackknife-covariance-estimation/ae-tendsto-card-smul-jack-cov.md)
- [Strong law of large numbers](../../../../Probability/distributions/continuous/continuous-distributions-sampling-identities-and/ae-tendsto-sample-mean.md)
- [Multivariate central limit theorem with a constructed limit](../../../../Probability/central-limit-theorems/multivariate-central-limit-theorem/exists-tendsto-in-distribution-inv-sqrt.md)
- [Slutsky's theorem (scalar-multiple form)](../../../../Probability/statistical-estimation/likelihood-fisher-information-and-efficiency/asymptotic-normality-of-maximum-likelihood/smul-of-tendsto-in-measure-const.md)

## Expansion

Separate estimation of the block covariance from consistency of the projected variance.
State the positivity requirement for studentization on the scalar projection.

## Sources

The equal-weight block model and the ratio inference above are derived here. For context
on block errors, not as a justification of the independence assumptions:

- N. Patterson et al., *Ancient admixture in human history*, Genetics 192 (2012), 1065–1093, <https://pmc.ncbi.nlm.nih.gov/articles/PMC3522152/>, D-statistics discussion of weighted block jackknife errors (not read; unverified).
