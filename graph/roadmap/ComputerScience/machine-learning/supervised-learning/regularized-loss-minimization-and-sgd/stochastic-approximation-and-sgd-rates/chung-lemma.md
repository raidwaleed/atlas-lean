# Chung's lemma on recursive inequalities

Let $c > p > 0$ and $d$ be real numbers and let $(b_n)_{n \ge 1}$ be a sequence of real numbers.

1. If, for all sufficiently large $n$,

    $$b_{n+1} \le \Bigl( 1 - \frac{c}{n} \Bigr) b_n + \frac{d}{n^{p+1}},$$

    then

    $$\limsup_{n \to \infty} n^p b_n \le \frac{d}{c - p}.$$

2. If the reverse inequality $b_{n+1} \ge (1 - c/n)\, b_n + d/n^{p+1}$ holds for all sufficiently large $n$, then

    $$\liminf_{n \to \infty} n^p b_n \ge \frac{d}{c - p}.$$

In particular, if equality holds for all sufficiently large $n$, then $n^p b_n \to d/(c - p)$.

## Expansion

Put $\beta_n = n^p b_n$. As $(1 + 1/n)^p = 1 + p/n + O(1/n^2)$, the first inequality becomes $\beta_{n+1} \le e_n \beta_n + d/n + O(1/n^2)$ with $e_n = 1 - (c - p)/n + O(1/n^2)$. For a number $m > d/(c - p)$ this gives $\beta_{n+1} - m \le e_n (\beta_n - m)$ for all large $n$. For all large $n$ one has $0 < e_n < 1$, and $\sum_n (1 - e_n) = \infty$, so the products of the $e_n$ tend to $0$, so the positive part of $\beta_n - m$ tends to $0$. The second part follows from the first one, applied to $-b_n$ and $-d$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Chung's article for the lemma on sequences that satisfy such a recursive inequality, compare the statement with it and give the place.

## Depends on

None.

## Proof depends on

- [Products of `1 - a` vanish](../../../reinforcement-learning/stochastic-approximation-and-q-learning/stochastic-approximation-and-temporal-difference/tendsto-prod-one-sub-of-tendsto-sum.md)

## Sources

- K. L. Chung, *On a stochastic approximation method*, Annals of Mathematical Statistics 25 (1954), 463–483 (not read; unverified).
