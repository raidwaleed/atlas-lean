# Bounded exit rates prevent explosion

Let $Q=(q_{ij})$ be a stable conservative rate matrix on a nonempty countable set $I$.
Let $\zeta$ be the explosion time of its minimal continuous-time Markov chain, with
$\mathbb P_i$ denoting the law from state $i$. If the exit rates $q_j=-q_{jj}$ satisfy
$\sup_{j\in I}q_j<\infty$, then $\mathbb P_i(\zeta=\infty)=1$ for every $i\in I$.

## Remarks

The [explosion time](../minimal-ctmcexplosion-time.md) is the supremum of the jump times.

The statement uses:

- [Minimal chain](../jump-and-holding-time-construction-for-minimal-ctmcs.md): the countable-state construction from a rate matrix.

## Proof sketch

Conditional on the jump chain, the [holding times are independent](../has-minimal-ctmcinput-law.md), with an [infinite hold at rate zero](../minimal-ctmcholding-measure.md); the others are [scalings](../../../../distributions/continuous/gamma-and-chi-square-laws/gamma-distribution/gamma-scaling/gamma-measure-map-const-mul.md) of rate-one exponential clocks. The [sum of independent standard exponential clocks diverges](../ae-tendsto-sum-clock-infinite-pi.md) almost surely.

## Sources

- F. M. Spieksma, *Kolmogorov forward equation and explosiveness in countable state Markov processes*, *Annals of Operations Research* 241 (2016), 3–22, §2, Assumption 2.1 and Lemma 2.2(i) (numbering of the author's manuscript dated 10 January 2012).
