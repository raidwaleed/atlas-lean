# Squared distance to a character twist

Let $f:\mathbb N\to\mathbb C$, let $q$ be a positive integer, and let $\chi$ be a complex Dirichlet character modulo $q$. For $t\in\mathbb R$ and $N\in\mathbb N=\{0,1,2,\ldots\}$, define the real number

$$
D_f(\chi,t;N)=\sum_{\substack{p\le N\\p\ \mathrm{prime}}}\frac{1-\operatorname{Re}\bigl(f(p)\overline{\chi(p)\exp(it\log p)}\bigr)}{p}.
$$

Here $\chi(p)$ is evaluated on the residue class of $p$ modulo $q$, $i$ is the imaginary unit, $\log$ is the real natural logarithm, and $\exp$ is the complex exponential. The overline denotes complex conjugation and $\operatorname{Re}$ denotes real part. Each denominator is a positive real number. The sum is finite and is $0$ for $N<2$.

## Depends on

- [Dirichlet character of a given modulus](../../../../zeta-l-functions/dirichlet-l-functions/conductors-and-primitive-dirichlet-characters/is-dirichlet-character-modulus.md)
- [Prime number](../../../../primes-primality/prime-number.md)
- [Complex exponential in real coordinates](../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-in-real-coordinates.md)
- [Real logarithm](../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md)
- [Sum over a finite set](../../../../../Algebra/big-operators/sums-and-products-over-finite-sets/sum.md)

## Proof depends on

None; this is a definition.

## Sources

- T. Tao, *The logarithmically averaged Chowla and Elliott conjectures for two-point correlations*, Forum of Mathematics, Pi 4 (2016), e8, [arXiv:1509.05422v4](https://arxiv.org/abs/1509.05422v4), Theorem 1.3, (1.6), p. 5, for the sum, written there with $p^{-it}$, a multiplicative function bounded by $1$ and a real cutoff.
- Standard pretentious-distance sum over primes stated here; compare [uniform nonpretentiousness against character twists](uniform-nonpretentiousness.md) and OpenAI (2026) (not read; unverified).
