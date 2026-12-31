# Comparing bounded sieve weights at a reduced prime cutoff

Let $x,z\ge 2$, $D>1$ and $H\ge 0$ be real. Write $P(u)$ for the product of
the primes strictly below $u$, with empty product $1$. All indices below are
positive integers. Suppose $a_n\ge 0$ for $n\le x$ and

$$
\left|\sum_{\substack{n\le x\\d\mid n}}a_n-\frac{x}{d}\right|\le \frac{H}{d}
\qquad(d\mid P(z),\ d<D).
$$

Let $b_d$ be real, with $|b_d|\le 1$ and $b_d=0$ unless $d\mid P(z)$ and $d<D$.
For a sign $\sigma\in\{1,-1\}$ assume

$$
\sigma\left(\sum_{d\mid m}b_d-\mathbf{1}_{m=1}\right)\le 0
\qquad(m\mid P(z)).
$$

Thus $\sigma=1$ describes lower weights and $\sigma=-1$ upper weights.
For every real $w$ with $\min(z,D)\le w\le z$ one has

$$
\sigma\left(x\sum_{d\mid P(z)}\frac{b_d}{d}
-\sum_{\substack{n\le x\\\gcd(n,P(w))=1}}a_n\right)
\le H(1+\log D).
$$

## Depends on

- [Real logarithm](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md)

## Proof depends on

- [Integral upper bound for the harmonic tail](../../../../Probability/martingales/optimal-stopping/secretary-problem/harmonic-tail-le-log-sub-log.md)

## Expansion

Identify the divisors carrying nonzero weights after reducing the prime cutoff.
Apply the sign condition at the common divisor $\gcd(n,P(w))$ and estimate the
total error after exchanging the two finite sums.

## Sources

The comparison for the whole interval of cutoffs is derived here.
