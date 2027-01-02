# Goncharov's central limit theorem for the number of cycles of a random permutation

For each integer $n \ge 1$ let $K_n$ be the [number of cycles](../../stirling-bell-eulerian/stirling-lah-numbers/stirling-numbers-of-the-first-kind/cycle-quotient-count.md) of a [uniformly distributed](../../../Probability/distributions/discrete/discrete-uniform-distribution/uniform-fintype.md) random permutation of $\{1, \dots, n\}$, where each fixed point counts as a cycle. Then, for every real $x$,

$$P \Bigl( \frac{K_n - \log n}{\sqrt{\log n}} \le x \Bigr) \longrightarrow \frac{1}{\sqrt{2\pi}} \int_{-\infty}^x e^{-u^2/2} \, du \qquad (n \to \infty),$$

where $\log$ is the natural logarithm and $n \ge 2$ on the left-hand side. That is, $(K_n - \log n)/\sqrt{\log n}$ converges in distribution to the standard [normal distribution](../../../Probability/distributions/continuous/gaussian-and-log-normal-laws/normal-distribution-on-the-real-line/gaussian-distribution-on-the-real-line.md).

## Expansion

The number of permutations of $n$ elements with $k$ cycles is the unsigned Stirling number of the first kind, and the generating polynomial of these numbers is $z(z+1) \cdots (z+n-1)$. Divided by $n!$ this is the product of the factors $(z + i - 1)/i$ for $1 \le i \le n$. So $K_n$ has the law of a sum of independent random variables $\xi_1, \dots, \xi_n$ with values in $\{0, 1\}$ and $P(\xi_i = 1) = 1/i$. Its mean is $\sum_{i \le n} 1/i$, which differs from $\log n$ by a bounded amount, and its variance is $\sum_{i \le n} (1/i - 1/i^2)$, which also differs from $\log n$ by a bounded amount. The centred summands divided by $\sqrt{\log n}$ are at most $1/\sqrt{\log n}$ in absolute value, so the Lindeberg condition holds, and the Lindeberg–Feller theorem gives the normal limit. By Slutsky's theorem the mean may be replaced by $\log n$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Goncharov's article for the limit law of the number of cycles, compare the statement and its normalisation with it and give the place.

## Depends on

- [Number of cycles of a permutation](../../stirling-bell-eulerian/stirling-lah-numbers/stirling-numbers-of-the-first-kind/cycle-quotient-count.md)
- [Uniform distribution on a finite type](../../../Probability/distributions/discrete/discrete-uniform-distribution/uniform-fintype.md)
- [Gaussian (normal) distribution on the real line](../../../Probability/distributions/continuous/gaussian-and-log-normal-laws/normal-distribution-on-the-real-line/gaussian-distribution-on-the-real-line.md)
- [Convergence in distribution through bounded continuous functions](../../../Probability/convergence-of-measures/convergence-in-distribution-and-bounded-continuous-functions/weak-convergence-bounded-continuous.md)

## Proof depends on

- [Number of permutations of a finite type](../../permutations/card-perm.md)
- [Counting cycles via the cycle type](../../stirling-bell-eulerian/stirling-lah-numbers/stirling-numbers-of-the-first-kind/cycle-quotient-count-eq.md)
- [Stirling numbers of the first kind count permutations by cycles](../../stirling-bell-eulerian/stirling-lah-numbers/stirling-numbers-of-the-first-kind/card-perm-cycle-count-eq-stirling-first.md)
- [Stirling numbers of the first kind and the rising factorial](../../stirling-bell-eulerian/stirling-lah-numbers/stirling-numbers-of-the-first-kind/sum-stirling-first-mul-pow.md)
- [Independence of σ-fields, random variables and events](../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/independence-sigma-fields.md)
- [Lindeberg condition for a triangular array](../../../Probability/central-limit-theorems/lindeberg-feller-central-limit-theorem/lindeberg-condition-triangular.md)
- [Lindeberg–Feller central limit theorem](../../../Probability/central-limit-theorems/lindeberg-feller-central-limit-theorem/lindeberg-feller-clt-triangular.md)
- [Slutsky's theorem (sum form)](../../../Probability/statistical-estimation/likelihood-fisher-information-and-efficiency/asymptotic-normality-of-maximum-likelihood/add-of-tendsto-in-measure-const.md)

## Sources

- V. L. Goncharov, *On the field of combinatory analysis*, American Mathematical Society Translations, Series 2, 19 (1962), 1–46, translated from the Russian original of 1944 (not read; unverified).
- W. Feller, *The fundamental limit theorems in probability*, Bulletin of the American Mathematical Society 51 (1945), 800–832 (not read; unverified).
