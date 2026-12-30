# Proof steps for Axler's bounds for the $n$th prime

- [Dusart's upper bound for the $n$th prime with constant $2$](dusart-upper-bound-for-the-nth-prime.md)
- [Dusart's bound with constant $2$ from a bound in the logarithm](dusart-bound-from-a-bound-in-the-logarithm.md)
- [Finite range of Dusart's upper bound for the $n$th prime](dusart-upper-bound-finite-range.md)
- [Nonnegativity of Axler's auxiliary function for the factor $0.87$](axler-log-comparison-auxiliary-function.md)
- [Certifying a positive natural ceiling](ceiling-certificate.md)
- [Testing primality up to the square root](primality-by-trial-division.md)
- [Axler's logarithmic comparison below the index cutoff](axler-finite-comparison.md)
- [$\log n \ge 0.87 \log p_n$ for large $n$](axler-log-comparison-from-the-upper-bound.md)
- [Nonnegativity of the auxiliary functions $H_1, \ldots, H_{10}$](nonnegativity-of-the-h-functions/README.md)

## Checking the finite range

The following procedure separates the cutoff from the prime comparisons. It need not be the algorithm Axler used.

1. **First excluded index.** For $B=\exp(\exp(3.046))$ and $m=1360409702$, check $m-1 < B\le m$. Use the [Taylor enclosure](../../../../../Analysis/numerical-analysis/interval-arithmetic-and-certified-computation/certified-numerical-analysis/exp-interval.md) with 16 terms at $3.046/4$. Raise its endpoints to the fourth power and check that they lie in $[L,U]=[21.0310517426004,21.0310517426006]$. Apply the same enclosure at $L/32$ and $U/32$. Raise the lower endpoint for $L/32$ and the upper endpoint for $U/32$ to the 32nd power to check the two bounds on $B$.
2. **Prime indices.** Sieve the integers from 2 in increasing order. For each $d\ge 2$, mark multiples of $d$ starting at $d^2$. Number the unmarked integers starting with $p_1=2$, keeping the count across blocks until reaching index $m-1$.
3. **Comparison.** At every index $1338564587\le n < m$, check $p_n^{87}\le n^{100}$ using integer arithmetic.
