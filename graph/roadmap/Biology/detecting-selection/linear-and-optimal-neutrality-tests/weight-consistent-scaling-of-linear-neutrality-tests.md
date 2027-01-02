# Weight-consistent scaling of linear neutrality tests

For a sample of $n \ge 2$ haploid sequences of length $L$, let $\xi_i$ count the sites whose derived allele occurs $i$ times, $1 \le i < n$. Take the neutral means $E(\xi_i) = \theta L/i$, where $\theta$ is the scaled mutation rate per base. The rate for the whole sequence in [Expected site frequency spectrum](../../coalescent-theory/site-frequency-spectrum/expected-site-frequency-spectrum/integral-sfs.md) is then $\theta L$.

Weight consistency asks that the weights of a [General linear neutrality test](linear-neutrality-test.md) follow the same function of the sample frequency $f=i/n$ as $n$ varies. For a fixed $\Omega$ on $(0,1)$ with $\int_0^1\Omega(f)\,df=0$, the target is $\Omega_i^{(n)}\simeq\Omega(i/n)$ up to a common positive factor (see [Rescaling the weights](linear-neutrality-test-const-mul.md)). The comparison of interest for [Tajima's D](../tajima-s-d/tajima-d.md) is between the mean number of pairwise differences and Watterson's estimator.

## Remarks

The source's claims beyond the statement above. Ramos-Onsins et al. give two examples of weights that are not functions of $i/n$. In the admixture example, the same excess of sites at frequencies between $0.3$ and $0.4$ can change the sign of the statistic when the sample size changes (Section 2.2.1, p. 4, with Fig. 1). In the bottleneck example, normalized weights proportional to $e^{-\alpha i}$ are replaced by normalized weights proportional to $e^{-\beta i/n}$, and these are weight-consistent (p. 6, Eqs. (14) and (15), with Eq. (10)). The source distinguishes this from statistical consistency.

## Depends on

- [General linear neutrality test](linear-neutrality-test.md)
- [Centred weight-consistent weights](centred-weights.md)
- [Normalized weight-consistent weights](normalized-weights.md)
- [Tajima's D](../tajima-s-d/tajima-d.md)
- [Expected site frequency spectrum](../../coalescent-theory/site-frequency-spectrum/expected-site-frequency-spectrum/integral-sfs.md)
- [Watterson's estimator is unbiased](../../coalescent-theory/kingman-s-coalescent-and-watterson-s-estimator/watterson-unbiased.md)

## Proof depends on

None.

## Expansion

The following questions concern claims attributed to Ramos-Onsins et al., Sections 2.1–2.2 (not read; unverified).

1. **Rate of agreement.** For weight functions $\omega,\omega'$ of integral one, set $\Omega=\omega-\omega'$. Compare the centred weights of $\Omega$ with $n$ times the normalized weights of $\omega,\omega'$ when both normalizing sums are nonzero. Does the claimed $O(1/n)$ bound hold for bounded, piecewise continuous functions? Distinguish this from the bounded variation hypothesis in [The two weight-consistent forms agree to `O(1 / n)`](exists-abs-mul-normalized-weights-sub-ce.md).
2. **Sample size and sign.** Under what sampling assumptions does weighting by $i/n$ keep the relative importance of each frequency class and the interpretation of the sign stable? Distinguish this question from [Sample allele frequency is unbiased](../../population-structure/f-statistics/abba-baba-test-and-f-statistic-estimators/integral-div-of-has-law-binomial.md). Specify when Achaz's admixture and bottleneck tests can change sign as $n$ grows and whether rescaling their parameters, for example replacing $e^{-\alpha i}$ by $e^{-\beta i/n}$ for fixed $\alpha,\beta>0$, restores weight consistency.
3. **Population-size cutoff.** For weights diverging at least as fast as the reciprocal of the distance to an endpoint, how does cutting off the integral at distance $1/N$ affect the two forms, where $N>1$ is the population size? For Watterson's weight $1/(f\log N)$ the lower cutoff is $1/N$. When the only dependence on $N$ is through nonzero multiplicative factors on $\omega$ or $\omega'$, does only the normalized form remove it? Compare [The normalized weights ignore constant factors](normalized-weights-const-mul.md) with the four-sequence example in [The centred weights depend on the cutoff](not-exists-centred-weights-four-eq-const.md), and specify when the example generalizes.

## Sources

- Weight consistency and the neutral means: S. E. Ramos-Onsins, G. Marmorini, G. Achaz and L. Ferretti, *A general framework for neutrality tests based on the site frequency spectrum*, Genes 14 (2023), 1714, <https://doi.org/10.3390/genes14091714> (PMC10531300), Section 1, Eq. (1), and Sections 2.1–2.2, Eqs. (3)–(11), including Section 2.2.2 on divergent weights (not read; unverified).
- General linear test: G. Achaz, *Frequency spectrum neutrality tests: one for all and all for one*, Genetics 183 (2009), 249–258, <https://doi.org/10.1534/genetics.109.104042> (not read; unverified).
