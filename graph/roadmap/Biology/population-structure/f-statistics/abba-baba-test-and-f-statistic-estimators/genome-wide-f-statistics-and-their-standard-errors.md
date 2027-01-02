# Genome-wide f-statistics at linked loci and their standard errors

Let $X$ run over finitely many populations. At the sites $i = 0, 1, \dots$ let $p_i = (p_{X, i})_X$ be random allele frequencies in $[0, 1]$. For each $X$ and $i$ let $K_{X, i}$ be the number of derived copies in a sample of $m_X \ge 2$ gene copies, and suppose that for given frequencies the counts $K_{X, i}$ at one site $i$ are independent for different $X$ and have the laws $\operatorname{Bin}(m_X, p_{X, i})$. Let $\hat F_i$ be a finite vector whose coordinates are the [$\hat f_2$](f2-hat.md), [$\hat f_3$](f3-hat.md) and [$\hat f_4$](f4-hat.md) estimators at the site $i$ for some choices of distinct populations, and let $F(p_i)$ be the vector of the values of $f_2$, $f_3$ and $f_4$ at the frequencies $p_i$. The genome-wide estimate is $\bar F_L = \frac1L \sum_{i < L} \hat F_i$.

1. (Unbiasedness.) $\mathbb E[\hat F_i \mid p_i] = F(p_i)$, so $\mathbb E \bar F_L = \frac1L \sum_{i < L} \mathbb E F(p_i)$. No assumption on the dependence between different sites is needed.
2. (Consistency for summable dependence.) If $(\hat F_i)$ is second-order stationary and the autocovariances of each coordinate are summable, then $\bar F_L \to \mathbb E F(p_0)$ in mean square.
3. (Independent blocks.) If the sites form blocks of a fixed length $\ell$ whose block means $z_1, z_2, \dots$ of the $\hat F_i$ are independent and identically distributed, then for $L = B \ell$ and $B \to \infty$ almost surely $\bar F_L \to \mathbb E z_1$. The [delete-one jackknife covariance](../../../../Probability/statistical-estimation/bootstrap-and-the-mallows-metric/jackknife-covariance-estimation/jack-cov.md) $V$ of the $B$ block means satisfies $L V \to \ell \operatorname{Cov}(z_1) = L \operatorname{Cov}(\bar F_L)$ almost surely.
4. (Linked loci.) Suppose that $(\hat F_i)$ is second-order stationary and that sites at a distance of more than $M$ are independent, in the sense of [$M$-dependence](../../../../Probability/statistical-estimation/bootstrap-and-the-mallows-metric/jackknife-covariance-estimation/m-dependent-sequence.md). Then $L \operatorname{Cov}(\bar F_L) \to \Gamma = \sum_{|h| \le M} \Gamma(h)$, where $\Gamma(h)$ is the covariance of $\hat F_0$ and $\hat F_h$ for $h \ge 0$ and $\Gamma(-h) = \Gamma(h)^{\mathsf T}$. If the number of the blocks and their length both tend to infinity, then $L V \to \Gamma$ in mean square, so the jackknife gives the correct standard errors. If the length $\ell$ of the blocks is fixed, the limit of $L V$ is $\sum_{|h| < \ell} (1 - |h| / \ell) \Gamma(h)$, which is in general different from $\Gamma$.

The statements 2 and 4 do not follow from an arbitrary mixing condition. All blocks have the same length here; the weighted jackknife for blocks of different lengths is not covered.

## Depends on

- [Unbiased f2 estimator](f2-hat.md)
- [Unbiased f3 estimator](f3-hat.md)
- [f4 estimator](f4-hat.md)
- [f2 statistic](../patterson-s-f-statistics/f2.md), [f3 statistic](../patterson-s-f-statistics/f3.md) and [f4 statistic](../patterson-s-f-statistics/f4.md), here at given frequencies
- [Binomial law as a probability measure](../../../../Probability/central-limit-theorems/poisson-limit-theorem/binomial-prob-measure.md)
- [Delete-one jackknife covariance](../../../../Probability/statistical-estimation/bootstrap-and-the-mallows-metric/jackknife-covariance-estimation/jack-cov.md)
- [M-dependent sequence](../../../../Probability/statistical-estimation/bootstrap-and-the-mallows-metric/jackknife-covariance-estimation/m-dependent-sequence.md)

## Proof depends on

- [Unbiased f2 estimator under binomial sampling](integral-f2-hat.md), given the frequencies $p_i$, for $\mathbb E[\hat f_2\mid p_i]=f_2(p_i)$.
- [Unbiased f3 estimator under binomial sampling](integral-f3-hat.md), given $p_i$, for $\mathbb E[\hat f_3\mid p_i]=f_3(p_i)$.
- [Unbiased f4 estimator under binomial sampling](integral-f4-hat.md), given $p_i$, for $\mathbb E[\hat f_4\mid p_i]=f_4(p_i)$.
- [Averages with summable autocovariances converge in mean square](tendsto-integral-sq-mean-sub.md), applied to each coordinate of $\hat F_i$, for item 2.
- [Strong law of large numbers](../../../../Probability/distributions/continuous/continuous-distributions-sampling-identities-and/ae-tendsto-sample-mean.md), applied to each coordinate of the block means $z_b$, for $\bar F_{B\ell}=\frac1B\sum_{b\le B}z_b\to\mathbb Ez_1$ almost surely in item 3.
- [Strong consistency of the scaled block jackknife covariance](../../../../Probability/statistical-estimation/bootstrap-and-the-mallows-metric/jackknife-covariance-estimation/ae-tendsto-card-smul-jack-cov.md), for $BV\to\operatorname{Cov}(z_1)$ almost surely, so $LV=\ell BV\to\ell\operatorname{Cov}(z_1)$ in item 3.
- [Covariance of averages of a stationary M-dependent sequence](../../../../Probability/statistical-estimation/bootstrap-and-the-mallows-metric/jackknife-covariance-estimation/covariance-of-averages-of-m-dependent-stationary-sequences.md), for $L\operatorname{Cov}(\bar F_L)=\Gamma_L=\sum_{|h|<L}(1-|h|/L)\Gamma(h)$, which equals $\sum_{|h|\le M}(1-|h|/L)\Gamma(h)$ for $L>M$ and tends to $\Gamma$, in item 4.
- [Limits of the block jackknife for M-dependent sequences](../../../../Probability/statistical-estimation/bootstrap-and-the-mallows-metric/jackknife-covariance-estimation/limits-of-the-block-jackknife-for-m-dependent-sequences.md), for the two limits of $LV$ in item 4, with the fourth-moment bound below.
- Bounds on the estimators: for $m\ge2$ and $0\le x\le m$, $0\le x/m\le1$ and $0\le\hat h(m,x)=x(m-x)/(m(m-1))\le m/(4(m-1))\le\tfrac12$, so $|\hat f_2|\le2$, $|\hat f_3|\le\tfrac32$ and $|\hat f_4|\le1$. Every coordinate of $\hat F_i$ lies in $[-2,2]$, so it is square integrable and its fourth central moments are at most $K=4^4$ (plain text).
- The conditional expectation of a function of the counts given $p_i$ is almost surely the integral of that function against the conditional law of the counts, here the product of the binomial laws $\operatorname{Bin}(m_X,p_{X,i})$, so it equals the integral computed on the unbiased-estimator pages; then the tower property and linearity of expectation give $\mathbb E\bar F_L=\frac1L\sum_{i<L}\mathbb EF(p_i)$ (plain text; Mathlib, `ProbabilityTheory.condExp_ae_eq_integral_condDistrib`, `MeasureTheory.integral_condExp`, `MeasureTheory.integral_finsetSum`).
- Applied entrywise to the coordinates $r,s$, covariance is bilinear, so $\operatorname{Cov}\bigl(\frac1B\sum_bz_b^{(r)},\frac1B\sum_{b'}z_{b'}^{(s)}\bigr)=\frac1{B^2}\sum_{b,b'}\operatorname{Cov}(z_b^{(r)},z_{b'}^{(s)})$, and for $b\ne b'$ the coordinates $z_b^{(r)}$ and $z_{b'}^{(s)}$ are independent as functions of independent blocks, so their covariance vanishes; this gives $\operatorname{Cov}(\bar F_L)=\operatorname{Cov}(z_1)/B$ (plain text; Mathlib, `ProbabilityTheory.covariance_sum_left`, `ProbabilityTheory.covariance_sum_right`, `ProbabilityTheory.covariance_smul_left`, `ProbabilityTheory.covariance_smul_right`, `ProbabilityTheory.IndepFun.comp`, `ProbabilityTheory.IndepFun.covariance_eq_zero`).
- Mean-square convergence of $L\,V_{rr}$ to a deterministic limit $a\ge0$ implies convergence in probability; as $\sqrt{\cdot}$ is continuous at $a$, for every $\eta>0$ there is $\delta>0$ with $\{|\sqrt{L\,V_{rr}}-\sqrt a|\ge\eta\}\subseteq\{|L\,V_{rr}-a|\ge\delta\}$, so $\sqrt{L\,V_{rr}}\to\sqrt a$ in probability (plain text; Mathlib, `MeasureTheory.tendstoInMeasure_of_tendsto_eLpNorm`, `Real.continuous_sqrt`, `MeasureTheory.measure_mono`).

## Expansion

A good expansion treats blocks of different lengths and the weighted block jackknife that is used in practice.

## Sources

- N. Patterson, P. Moorjani, Y. Luo, S. Mallick, N. Rohland, Y. Zhan, T. Genschoreck, T. Webster and D. Reich, "Ancient admixture in human history", *Genetics* 192(3) (2012), 1065–1093, <https://doi.org/10.1534/genetics.112.145037> (not read; unverified), for standard errors of f-statistics by the block jackknife, as background.

The statements for dependent sites and their proofs are derived here.
