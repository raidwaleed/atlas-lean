# Stationary law of the configuration process without mergers

Let $B$ be a random variable on $\{1, \dots, m\}$ with $b_j = \mathbb P(B = j)$, $b_m > 0$ and
$\gcd \{ j : b_j > 0 \} = 1$, and let $\ell \ge 1$. The configuration process of $\ell$ ancestral lines without
mergers is the Markov chain on the set $\{ x \in \mathbb N^m : x_1 + \dots + x_m = \ell \}$ of
[configurations](../weak-seed-bank-configuration.md) of level $\ell$ that goes from $x$ to
$(x_2, \dots, x_m, 0) + M$, where $M$ has the multinomial distribution of $x_1$ throws with cell probabilities
$b_1, \dots, b_m$, which is the law of the [relocation counts](../weak-seed-bank-relocations.md) of $x_1$ balls in the
weak seed-bank urn. Here $x_j$ is the number of lines with residual age $j - 1$ when the residual ages of the $\ell$
lines are independent [residual-age chains](residual-age-chain-of-an-ancestral-line.md) of $B$. The unique stationary
distribution of this process is the multinomial distribution of $\ell$ throws with cell probabilities

$$\beta_j = \frac{\mathbb P(B \ge j)}{\mathbb E B}, \qquad 1 \le j \le m ,$$

and from every initial configuration the law after $k$ steps converges to it as $k \to \infty$.

For two such lines the pair of residual ages is itself an irreducible, aperiodic and hence ergodic Markov chain on
$\{0, \dots, m - 1\}^2$, with stationary law $\pi \otimes \pi$, where $\pi(r) = \beta_{r+1}$ is the
[stationary law of one residual age](stationary-law-of-the-residual-age-chain.md).

## Depends on

- [Residual-age chain of an ancestral line](residual-age-chain-of-an-ancestral-line.md)
- [Configuration and ancestor count in the weak seed bank](../weak-seed-bank-configuration.md)
- [Multinomial distribution](../../../../../Probability/distributions/discrete/multinomial-laws-and-agreement-coupled-labellings/multinomial-distribution/multinomial.md)
- [Irreducible stochastic matrix](../../../../../Probability/markov-chains/stationary-laws-reversibility-and-absorption-in-finite-chains/kolmogorov-s-criterion-for-reversibility/is-irreducible.md)
- [Ergodic finite Markov chain](../../../../../Probability/markov-chains/mixing-times-and-card-shuffling/convergence-theorem-for-finite-markov-chains/is-ergodic.md)
- [Stationary distribution](../../../../../Probability/markov-chains/stationary-laws-reversibility-and-absorption-in-finite-chains/kolmogorov-s-criterion-for-reversibility/is-stationary.md)

## Proof depends on

- [Stationary law of the residual-age chain](stationary-law-of-the-residual-age-chain.md)
- [Strong lumpability onto the image of a finite Markov chain](../../../../../Probability/markov-chains/stationary-laws-reversibility-and-absorption-in-finite-chains/finite-markov-chains/strong-lumpability-of-finite-markov-chains.md)
- [Mixed-product rule for Kronecker products over a finite set](../../../../../LinearAlgebra/matrix-algebra/tensor-contractions-and-kronecker-products/finset-kron-mul-finset-kron.md)
- [Multinomial law of the histogram of a finite independent sample](../../../../../Probability/distributions/discrete/multinomial-laws-and-agreement-coupled-labellings/has-law-fin-histogram.md)
- [Uniqueness of the stationary distribution of a primitive chain](../../../../../Probability/markov-chains/mixing-times-and-card-shuffling/convergence-theorem-for-finite-markov-chains/stationary-unique.md)
- [Convergence of matrix powers to the stationary distribution](../../../../../Probability/markov-chains/mixing-times-and-card-shuffling/convergence-theorem-for-finite-markov-chains/tendsto-pow-apply.md)

## Sources

- I. Kaj, S. M. Krone and M. Lascoux, "Coalescent theory for seed bank models", Journal of Applied Probability 38 (2001), 285–300, <https://doi.org/10.1239/jap/996986745>; author preprint dated 22 September 2000, Section 2, equation (4) and Lemma 1 (the unique stationary law $\mathrm{Mult}(\ell; \beta_1, \dots, \beta_m)$ of the configuration process on a fixed level), and Section 3, equations (11)–(12) (the limit of the powers of its transition matrix); the condition on the greatest common divisor is not stated there.
- R. Durrett, *Probability: Theory and Examples*, 5th ed., Cambridge University Press (2019); author's version 5 of 11 January 2019, proof of Theorem 5.6.6, pp. 313–314 (two independent copies of an irreducible aperiodic chain: irreducibility and the product stationary law).
