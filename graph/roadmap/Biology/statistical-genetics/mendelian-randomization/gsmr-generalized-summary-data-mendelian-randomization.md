# Generalized summary-data-based Mendelian randomization (GSMR)

Let $z_1,\dots,z_m$ be SNPs associated with an exposure $x$ (near-independent after clumping, with residual LD correlations $r_{ij}$ known from a reference panel). For each SNP let $\hat b_{zx(i)}$ and $\hat b_{zy(i)}$ be its marginal effect estimates on the exposure and on the outcome $y$, from independent samples, with sampling variances $\operatorname{var}(\hat b_{zx(i)})$ and $\operatorname{var}(\hat b_{zy(i)})$. The single-SNP ratio estimate is $\hat b_{xy(i)} = \hat b_{zy(i)} / \hat b_{zx(i)}$.

**Instruments.** The population follows a linear causal model in which the outcome changes by $b_{xy}$ per unit change of the exposure, whatever the SNP values (a constant causal effect), and no SNP affects the outcome at fixed exposure (no pleiotropy). Each SNP $z_i$ is square integrable with positive variance and independent of the outcome residual, and it is associated with the exposure: its population marginal effect $b_{zx(i)} = \operatorname{cov}(z_i, x)/\operatorname{var}(z_i)$ is nonzero; $b_{zy(i)} = \operatorname{cov}(z_i, y)/\operatorname{var}(z_i)$ is its marginal effect on the outcome. The estimates $\hat b_{zx(i)}$, $\hat b_{zy(i)}$ are square integrable and unbiased for $b_{zx(i)}$, $b_{zy(i)}$, the exposure and outcome estimates are independent, and for $i \ne j$ the covariance of $\hat b_{zx(i)}$ and $\hat b_{zx(j)}$ is $r_{ij}\sqrt{\operatorname{var}(\hat b_{zx(i)})\operatorname{var}(\hat b_{zx(j)})}$, and likewise for the outcome estimates, where the LD matrix $(r_{ij})$ is positive semidefinite with unit diagonal and $m \ge 1$. Then every population ratio is the causal effect: $b_{zy(i)}/b_{zx(i)} = b_{xy}$ for all $i$.

**Working approximation.** The ratio vector $\hat{\boldsymbol b}_{xy} = (\hat b_{xy(1)},\dots,\hat b_{xy(m)})^\top$ is approximated by the Gaussian working law

$$N(\mathbf 1\, b_{xy},\, V),$$

where, by the delta method, the diagonal and off-diagonal entries of $V$ are

$$V_{ii} = b_{xy(i)}^2\left(\frac{\operatorname{var}(\hat b_{zx(i)})}{b_{zx(i)}^2} + \frac{\operatorname{var}(\hat b_{zy(i)})}{b_{zy(i)}^2} - \frac{\operatorname{var}(\hat b_{zx(i)})^2}{b_{zx(i)}^4}\right),$$

$$V_{ij} = \frac{r_{ij}\sqrt{\operatorname{var}(\hat b_{zy(i)})\operatorname{var}(\hat b_{zy(j)})}}{b_{zx(i)}b_{zx(j)}} + b_{xy(i)}b_{xy(j)}\left(\frac{r_{ij}\sqrt{\operatorname{var}(\hat b_{zx(i)})\operatorname{var}(\hat b_{zx(j)})}}{b_{zx(i)}b_{zx(j)}} - \frac{\operatorname{var}(\hat b_{zx(i)})\operatorname{var}(\hat b_{zx(j)})}{b_{zx(i)}^2 b_{zx(j)}^2}\right) \quad (i \ne j),$$

with $b_{xy(i)} = b_{zy(i)}/b_{zx(i)}$, and with the effects $b_{zx(i)}$, $b_{zy(i)}$ in these entries replaced by their estimates in one observed summary record: this requires every observed $\hat b_{zx(i)}$ and $\hat b_{zy(i)}$ to be nonzero, and $V$ is assumed positive definite (assumed here; not stated in the source). The covariance is then held fixed. This working experiment is not the sampling law of the observed ratios: those need not even have expectations, since an independent noisy denominator with a normal density positive at zero can make the ratio non-integrable.

**Estimator.** The GSMR estimate is the generalized least-squares estimate of the common mean,

$$\hat b_{xy} = (\mathbf 1^\top V^{-1}\mathbf 1)^{-1}\,\mathbf 1^\top V^{-1}\hat{\boldsymbol b}_{xy}, \qquad \operatorname{var}(\hat b_{xy}) = (\mathbf 1^\top V^{-1}\mathbf 1)^{-1} > 0,$$

and for the observed ratio vector it minimises $c \mapsto (\hat{\boldsymbol b}_{xy} - c\mathbf 1)^\top V^{-1}(\hat{\boldsymbol b}_{xy} - c\mathbf 1)$. Causality is tested with $T_{\mathrm{GSMR}} = \hat b_{xy}^2/\operatorname{var}(\hat b_{xy})$, the square of $\hat b_{xy}/\sqrt{\operatorname{var}(\hat b_{xy})}$. In the working experiment, with the ratio vector distributed as $N(\mathbf 1 b_{xy}, V)$ for the fixed $V$, the estimate has mean $b_{xy}$ and variance $(\mathbf 1^\top V^{-1}\mathbf 1)^{-1}$, and under $b_{xy} = 0$ the standardized estimate is $N(0,1)$ and $T_{\mathrm{GSMR}}$ is $\chi^2_1$. These laws refer to the working experiment, not to the observed estimate with $V$ re-evaluated at each random summary record.

## Remarks

The source's claims beyond the statement above. Under $\hat{\boldsymbol b}_{xy} \sim N(\mathbf 1 b_{xy}, V)$ the log-likelihood in $b_{xy}$ is $-\tfrac12(\hat{\boldsymbol b}_{xy} - \mathbf 1 b_{xy})^\top V^{-1}(\hat{\boldsymbol b}_{xy} - \mathbf 1 b_{xy})$; setting its derivative to zero gives the displayed estimator, and its variance is the inverse Fisher information $(\mathbf 1^\top V^{-1}\mathbf 1)^{-1}$. When $V$ is diagonal and the exposure-side variance terms are dropped, $V_{ii} = \operatorname{var}(\hat b_{zy(i)})/b_{zx(i)}^2$ and $\hat b_{xy}$ reduces to the inverse-variance-weighted estimate. Because log odds ratios are free of ascertainment bias, the method applies to case–control outcomes and the estimate refers to the general population.

## Depends on

- [Ratio estimate of a single SNP](ratio-estimate.md)

## Sources

- Z. Zhu, Z. Zheng, F. Zhang et al., "Causal associations between risk factors and common diseases inferred from GWAS summary data", Nature Communications (2018), Methods ("The GSMR method", "Removal of pleiotropic SNPs by HEIDI-outlier", "Multi-trait conditional GWAS analysis using summary data"), <https://doi.org/10.1038/s41467-017-02317-2> (PMC5768719).
