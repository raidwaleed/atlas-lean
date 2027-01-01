# Likelihood for parental-age effects with partially phased de novo mutations

**Model.** Consider a finite family of independent probands. For proband $i$ with maternal and paternal ages $G_{M,i}$, $G_{P,i}$ at conception, the expected numbers of maternal and paternal de novo mutations are linear in age,

$$\lambda_{M,i} = \beta_{0,M} + \beta_M G_{M,i}, \qquad \lambda_{P,i} = \beta_{0,P} + \beta_P G_{P,i},$$

with real coefficients $\beta$ shared by all probands. Both means must be nonnegative at every observed age; the intercepts need not be nonnegative.

For each parent, use the [joint law of the total and phased counts](phasing-law.md) as in the [paternal fraction model](paternal-fraction-of-phased-de-novo-mutations.md). The counts $X_{M,i}$ and $X_{P,i}$ are independent Poisson variables with the respective means above. Each mutation is phased independently with probability $p_i\in[0,1]$ regardless of origin. Given the totals, the phased counts $Y_{M,i}$ and $Y_{P,i}$ are independent binomial variables with those numbers of trials and success probability $p_i$. The unphased count is $Y_{U,i} = (X_{M,i} - Y_{M,i}) + (X_{P,i} - Y_{P,i})$, with each difference truncated at zero.

**Proposition.** The probability of observing nonnegative integer counts $(y_M, y_P, y_U)$ for proband $i$ factorizes as

$$L_i = \underbrace{\frac{p_i^{\,y_M + y_P}(1 - p_i)^{y_U}}{y_M!\,y_P!\,y_U!}}_{C_i} \cdot \underbrace{\lambda_{M,i}^{\,y_M}\,\lambda_{P,i}^{\,y_P}\,(\lambda_{M,i} + \lambda_{P,i})^{y_U}\,e^{-(\lambda_{M,i} + \lambda_{P,i})}}_{\text{mutation parameters}}.$$

Here $C_i$ is the phasing factor and $0^0=1$. Equivalently, $Y_{M,i}$, $Y_{P,i}$, $Y_{U,i}$ are independent Poisson variables with means $p_i\lambda_{M,i}$, $p_i\lambda_{P,i}$ and $(1 - p_i)(\lambda_{M,i} + \lambda_{P,i})$.

For a positive total count, $(y_M+y_P)/(y_M+y_P+y_U)$ maximizes $L_i$ over $p_i\in[0,1]$. For a zero total, $L_i$ is constant in $p_i$.

Writing the proband index on each count, the joint log-likelihood is $\log(\prod_i L_i) = \log(\prod_i C_i)+\ell(\beta)$, where

$$\ell(\beta) = \sum_{i}\Bigl[y_{M,i}\log\lambda_{M,i} + y_{P,i}\log\lambda_{P,i} + y_{U,i}\log(\lambda_{M,i} + \lambda_{P,i}) - (\lambda_{M,i} + \lambda_{P,i})\Bigr].$$

Use $\log 0=-\infty$ and $0\log 0=0$. Empty products are one and empty sums zero. If $\prod_i C_i>0$, the maximizers of $\prod_i L_i$ over the admissible coefficients are exactly those of $\ell(\beta)$.

## Proof sketch

Sum over the unobserved split $X_{M,i} = y_M + j$, $X_{P,i} = y_P + y_U - j$, $j = 0, \dots, y_U$. Suppressing $i$ on $p$ and the two means, each term is

$$\binom{y_M + j}{y_M}\binom{y_P + y_U - j}{y_P} p^{\,y_M + y_P}(1-p)^{y_U}\, e^{-\lambda_M - \lambda_P}\frac{\lambda_M^{\,y_M + j}\lambda_P^{\,y_P + y_U - j}}{(y_M + j)!\,(y_P + y_U - j)!},$$

which simplifies to $\frac{p^{y_M+y_P}(1-p)^{y_U}}{y_M!\,y_P!}e^{-\lambda_M-\lambda_P}\lambda_M^{y_M}\lambda_P^{y_P}\cdot\frac{\lambda_M^{j}\lambda_P^{y_U-j}}{j!\,(y_U-j)!}$. The binomial theorem gives $\sum_j \lambda_M^j\lambda_P^{y_U-j}/(j!(y_U-j)!) = (\lambda_M + \lambda_P)^{y_U}/y_U!$, which yields $L_i$. The independent-Poisson form follows by Poisson thinning: phased maternal, phased paternal and unphased mutations are the three cells of a multinomial thinning of the merged Poisson stream.

## Remarks

The source's claims beyond the statement above.

Exponential post-puberty age effects $a + \exp[b(G - 13) + c]$ can replace the linear means and be compared by AIC (Gao et al., Materials and Methods, “Test for Alternative Models for Parental Age Effects”) (not read; unverified).

## Sources

- Z. Gao, P. Moorjani, T. A. Sasani, B. S. Pedersen, A. R. Quinlan, L. B. Jorde, G. Amster, M. Przeworski, *Overlooked roles of DNA damage and maternal age in generating human germline mutations*, Proc. Natl. Acad. Sci. USA 116 (2019), <https://doi.org/10.1073/pnas.1901259116>, PMCID PMC6511033. Materials and Methods, “Estimation of Sex-Specific Mutation Parameters with a Model-Based Approach” (not read; unverified). The independent-Poisson formulation and boundary conventions are not attributed to the paper.
