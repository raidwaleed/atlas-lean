# Transmission-based false discovery rate for de novo mutations

For $y$ putative de novo mutations (DNMs) and a fitted number $\hat w$ of real calls, both nonnegative integers, the **fitted false discovery fraction** is

$$\widehat{\mathrm{FDR}}(y,\hat w)=\frac{\max(y-\hat w,0)}{y}.$$

The subtraction is truncated at zero and division is real, with division by zero defined to give zero. Thus the fraction is zero if $y=0$ or $\hat w>y$. For $y\ge 1$ and $\hat w\le y$ it [equals the proportion of calls fitted as false](../../false-discovery-fraction-eq.md), $1-\hat w/y$.

## Fitting the true count from transmission

For a trio with $y\ge 1$ calls in the parent, let $z$ count the calls observed in the child and let $q\in(0,1)$ be the probability of observing a real call. The [observation model](../../has-law-observed-count.md) supplies the likelihood for the number of real calls. Fit $\hat w$ by [maximizing this likelihood](../../../../../Probability/statistical-estimation/likelihood-fisher-information-and-efficiency/likelihood-and-maximum-likelihood-estimators/binomial-size-mle.md) over integers from $z$ to $y$.

The [successive likelihood ratio](../../../../../Probability/statistical-estimation/likelihood-fisher-information-and-efficiency/likelihood-and-maximum-likelihood-estimators/binomial-size-likelihood-ratio.md) helps compare candidate counts. For [ties](../../../../../Probability/statistical-estimation/likelihood-fisher-information-and-efficiency/likelihood-and-maximum-likelihood-estimators/is-max-on-binomial-size-iff-floor.md), see the [least fitted false discovery fraction](../../is-least-fitted-false-discovery-fraction.md). For two children, see the [sibling observation counts](../../has-law-sibling-counts.md) and [pattern probabilities](../../measure-real-sibling-pattern.md).

## Proof sketch

For $L(w)=\binom{w}{z}q^z(1-q)^{w-z}$ and $w>z$, the ratio $L(w)/L(w-1)=(1-q)w/(w-z)$ follows from $\binom{w}{z} / \binom{w-1}{z} = w/(w - z)$. Since $z/q \ge z$, the unimodal likelihood restricted to $[z, y]$ peaks at $\min(y, \lfloor z/q \rfloor)$. For $z = 0$, $L(w) = (1 - q)^w$ is decreasing. If $z/q$ is a positive integer at most $y$, then $z/q-1$ also maximizes $L$.

## Remarks

The source's claims beyond the statement above.

Wu et al. take $q$ from simulated DNMs passed through the same pipeline, rather than exactly $1/2$, because detection power is below one and joint calling up-weights variants seen several times; for one human trio, $44$ of $89$ DNMs were seen in the offspring against an expected $89 \times 0.492 \approx 44$, giving $\widehat{\mathrm{FDR}} \approx 0$, consistent with Sanger validation.

## Sources

- F. L. Wu, A. I. Strand, L. A. Cox, C. Ober, J. D. Wall, P. Moorjani and M. Przeworski, "A comparison of humans and baboons suggests germline mutation rates do not track cell divisions", PLoS Biology 18 (2020), e3000838, Methods "Estimating FDRs", <https://doi.org/10.1371/journal.pbio.3000838>, PMCID PMC7467331.
