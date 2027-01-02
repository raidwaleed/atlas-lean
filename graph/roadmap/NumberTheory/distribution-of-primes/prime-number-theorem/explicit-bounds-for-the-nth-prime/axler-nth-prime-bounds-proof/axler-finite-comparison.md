# Axler's logarithmic comparison below the index cutoff

Write $p_n$ for the $n$th prime in increasing order, starting with $p_1=2$. Let $\log$ denote the natural logarithm and put $B=\exp(\exp(3.046))$. For every integer $n$ with $1338564587\le n < B$,

$$
\log n\ge 0.87\log p_n.
$$

## Depends on

- [The $m$-th prime, counted from one](../../../prime-gaps-short-intervals/bonse-s-inequality/prime-nth.md), for $p_n$.
- [Real logarithm](../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md), for $\log$ and its inverse $\exp$.

## Proof depends on

- [Certifying a positive natural ceiling](ceiling-certificate.md), to test $m=1360409702$ as the first excluded index.
- [Taylor enclosure of the exponential](../../../../../Analysis/numerical-analysis/interval-arithmetic-and-certified-computation/certified-numerical-analysis/exp-interval.md), for rational bounds at both stages of the nested exponential.
- [Testing primality up to the square root](primality-by-trial-division.md), for the sieve.
- [Recovering a prime from its index](../../../../arithmetic-functions/multiplicative-functions/completely-additive-height-functions/nth-prime-one-count.md), to label each prime by one plus the number of smaller primes.
- [Natural logarithm of a natural-number power](../../../../../Biology/bioinformatics/statistical-models-of-genomic-data/allelic-imbalance-overdispersion/log-unaligned-penalty.md), for the exponents $87$ and $100$.
- [Comparing positive numbers by their logarithms](../../../../../Biology/cancer-genomics/molecular-timing-of-copy-number-gains/complete-score-stops-iff.md), to use the integer test $p_n^{87}\le n^{100}$ at every index.

## Sources

- C. Axler, [*New Estimates for the nth Prime Number*](https://cs.uwaterloo.ca/journals/JIS/VOL22/Axler/axler17.pdf#page=11), Journal of Integer Sequences 22 (2019), Article 19.4.2, p. 11, Lemma 15 and the final two sentences of its proof reporting a computer check without specifying the algorithm, lines 527–531 and 539–540 of [the journal's LaTeX source](https://cs.uwaterloo.ca/journals/JIS/VOL22/Axler/axler17.tex) (not read; unverified).
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: `Real.exp_bound`, `Real.exp_nat_mul` and `Real.exp_le_exp` for the exponential enclosures, `Nat.lt_ceil` for the strict cutoff, and `Nat.count_eq_card_filter_range` and `Nat.nth_count` for the enumeration.
