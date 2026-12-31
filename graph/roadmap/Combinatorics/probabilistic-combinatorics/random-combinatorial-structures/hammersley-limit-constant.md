# Hammersley's limit constant for the longest increasing subsequence of a random permutation

For each integer $n \ge 1$ let $\pi_n$ be a [uniformly distributed](../../../Probability/distributions/discrete/discrete-uniform-distribution/uniform-fintype.md) random permutation of $\{1, \dots, n\}$, and let $\ell_n$ be the [length of a longest increasing subsequence](../../../ComputerScience/dynamic-programming/longest-increasing-subsequence/is-lislength.md) of $\pi_n(1), \dots, \pi_n(n)$, that is, the largest $k$ for which there are indices $i_1 < \dots < i_k$ with $\pi_n(i_1) < \dots < \pi_n(i_k)$.

There is a real constant $c > 0$ such that $\ell_n / \sqrt{n}$ converges to $c$ in probability: for every $\varepsilon > 0$,

$$P \Bigl( \Bigl| \frac{\ell_n}{\sqrt{n}} - c \Bigr| > \varepsilon \Bigr) \longrightarrow 0 \qquad (n \to \infty).$$

## Expansion

Take a Poisson point process of intensity $1$ in the square $(0, t]^2$, and let $L_t$ be the largest number of its points that form a chain, that is, that increase strictly in both coordinates. Given that the process has $n \ge 1$ points, $L_t$ has the law of $\ell_n$. Chains in the diagonal squares $((i-1)r, ir]^2$ can be joined, so $L_t$ is at least the sum of $\lfloor t/r \rfloor$ independent copies of $L_r$. This is the superadditivity from which the constant comes. The expected number of chains of length $k$ is $t^{2k}/(k!)^2$, so $E L_t / t$ is bounded, and its supremum $c$ over $t > 0$ is finite and positive. By the law of large numbers, $P(L_t / t > a) \to 1$ for each fixed $a < c$. Since its mean is at most $c$, it converges to $c$ in mean. Finally, $\ell_n$ is stochastically nondecreasing in $n$, and the number of points in the square is close to $t^2$, so $L_t$ can be compared with $\ell_n$ for $t$ slightly below and slightly above $\sqrt{n}$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Hammersley's article for the limit of the length of the longest increasing subsequence divided by the square root of the length, compare the statement and its mode of convergence with it and give the place.

## Depends on

- [Uniform distribution on a finite type](../../../Probability/distributions/discrete/discrete-uniform-distribution/uniform-fintype.md)
- [Length of a longest increasing subsequence](../../../ComputerScience/dynamic-programming/longest-increasing-subsequence/is-lislength.md)
- [Convergence in measure in the textbook ε-formulation](../../../Probability/convergence-of-measures/convergence-in-probability/tendsto-in-measure-iff-tendsto-measure-a.md)

## Proof depends on

- [Poisson point process with finite intensity](../../../Probability/point-processes/poisson-point-processes/poisson-point-process.md)
- [Point counts of a Poisson point process are Poisson](../../../Probability/point-processes/poisson-point-processes/map-apply-eq-poisson-measure.md)
- [Restriction theorem](../../../Probability/point-processes/poisson-point-processes/map-restrict-pi.md)
- [Mapping theorem](../../../Probability/point-processes/poisson-point-processes/map-map.md)
- [Factorial moments of the Poisson law](../../../Probability/distributions/discrete/poisson-laws-and-binomial-thinning/moments-kernels-and-identifiability-of-the-poiss/factorial-moments-of-the-poisson-law.md)
- [A Poisson variable has a finite second moment](../../../Probability/distributions/discrete/poisson-laws-and-binomial-thinning/moments-kernels-and-identifiability-of-the-poiss/integrable-nat-cast-sq-poisson-measure.md)
- [Variance of the Poisson distribution](../../../Probability/distributions/discrete/poisson-laws-and-binomial-thinning/moments-kernels-and-identifiability-of-the-poiss/variance-nat-cast-poisson-measure.md)
- [Chebyshev's inequality](../../../Probability/moments/variances-and-covariances/chebyshev-s-inequality/meas-ge-le-variance-div-sq.md)
- [L² weak law of large numbers](../../../Probability/laws-of-large-numbers/l2-weak-law-of-large-numbers/l2-weak-law.md)

## Sources

- J. M. Hammersley, *A few seedlings of research*, Proceedings of the Sixth Berkeley Symposium on Mathematical Statistics and Probability, Volume 1, University of California Press, 1972, 345–394 (not read; unverified).
- D. Romik, *The Surprising Mathematics of Longest Increasing Subsequences*, Cambridge University Press, 2015 (not read; unverified).
