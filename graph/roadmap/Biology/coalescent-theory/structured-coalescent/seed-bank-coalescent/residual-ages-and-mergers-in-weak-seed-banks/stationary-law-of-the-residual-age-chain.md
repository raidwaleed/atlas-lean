# Stationary law of the residual-age chain

Let $B$ be a random variable on $\{1, \dots, m\}$ with $b_j = \mathbb P(B = j)$ and $b_m > 0$. The
[residual-age chain](residual-age-chain-of-an-ancestral-line.md) of $B$ on $\{0, \dots, m - 1\}$ is irreducible, and
its unique stationary distribution is

$$\pi(r) = \frac{\mathbb P(B \ge r + 1)}{\mathbb E B}, \qquad 0 \le r \le m - 1 ;$$

in particular $\pi(0) = 1/\mathbb E B$. If also $\gcd \{ j : b_j > 0 \} = 1$, the chain is aperiodic and ergodic:
some power of its transition matrix has all entries positive.

Set $\pi(m)=0$. The balance equations $\pi(r)=\pi(r+1)+\pi(0)b_{r+1}$ give $\pi(r)=\pi(0)\mathbb P(B>r)$; summing over $0\le r<m$ gives $1=\pi(0)\mathbb E B$. The chain can reach every state by jumping from $0$ to $m-1$ and counting down, and the possible first return times to $0$ are exactly the support of $B$, so the gcd condition makes it aperiodic.

## Depends on

- [Residual-age chain of an ancestral line](residual-age-chain-of-an-ancestral-line.md)
- [Irreducible stochastic matrix](../../../../../Probability/markov-chains/stationary-laws-reversibility-and-absorption-in-finite-chains/kolmogorov-s-criterion-for-reversibility/is-irreducible.md)
- [Stationary distribution](../../../../../Probability/markov-chains/stationary-laws-reversibility-and-absorption-in-finite-chains/kolmogorov-s-criterion-for-reversibility/is-stationary.md)
- [Ergodic finite Markov chain](../../../../../Probability/markov-chains/mixing-times-and-card-shuffling/convergence-theorem-for-finite-markov-chains/is-ergodic.md)

## Proof depends on

- [Unique stationary vector of a stochastic matrix with a state reachable from all](../../../../../Probability/markov-chains/mixing-times-and-card-shuffling/convergence-theorem-for-finite-markov-chains/eq-of-vec-mul-eq-self-of-reachable.md)
- [Large multiples of a set gcd lie in its generated additive submonoid](../../../../../NumberTheory/numerical-semigroups/large-multiples-of-a-set-gcd-are-generated.md)

## Sources

- I. Kaj, S. M. Krone and M. Lascoux, "Coalescent theory for seed bank models", Journal of Applied Probability 38 (2001), 285–300, <https://doi.org/10.1239/jap/996986745>; author preprint dated 22 September 2000, Section 2, equations (5)–(6) and Lemma 1 for a single line (the unique stationary law $\beta_j = \mathbb P(B \ge j)/\mathbb E B$, with $\beta_j = \pi(j - 1)$).
- R. Durrett, *Probability: Theory and Examples*, 5th ed., Cambridge University Press (2019); author's version 5 of 11 January 2019, Example 5.5.8, p. 304 (for the renewal chain: irreducibility on the states below the largest value of $B$ and the stationary law), Theorem 5.5.9, p. 304 (uniqueness), and Section 5.6, p. 313 (aperiodicity under the condition on the greatest common divisor, and Lemma 5.6.5).
