# Stationary average of the merger probability in the weak seed-bank model

Let $B$ be a random variable on $\{1, \dots, m\}$ with $b_j = \mathbb P(B = j)$, and put
$\beta_j = \mathbb P(B \ge j)/\mathbb E B$ for $1 \le j \le m$ and $\beta = \beta_1 = 1/\mathbb E B$. For
$x \in \mathbb N^m$ let

$$\rho(x) = x_1 \sum_{i=1}^{m-1} x_{i+1} b_i + \binom{x_1}{2} \sum_{i=1}^{m} b_i^2 ,$$

the first-order rate of the [one-step merger probability](one-step-merger-probability.md). Let $\ell \ge 2$ and let
$X = (X_1, \dots, X_m)$ have the multinomial distribution of $\ell$ throws with cell probabilities
$\beta_1, \dots, \beta_m$; if $b_m > 0$ and $\gcd \{ j : b_j > 0 \} = 1$, this is the
[stationary law of the configuration process without mergers](stationary-law-of-the-configuration-process.md). Then

$$\mathbb E\, \rho(X) = \beta^2 \binom{\ell}{2} .$$

Consider a step of the [space-time urn for the weak seed bank](../weak-seed-bank-urn.md) with $N \ge \ell$ individuals
per generation and seed ages distributed as $B$, from a window with $\ell$ balls whose
[configuration](../weak-seed-bank-configuration.md) has the law of $X$. As $N \to \infty$ with $\ell$ and the law of
$B$ fixed, some of these balls merge in this step with probability $\beta^2 \binom{\ell}{2} / N + O(N^{-2})$.

For two balls whose residual ages are independent with law $\pi(r) = \beta_{r+1}$, $0 \le r \le m - 1$, the average of
the exact pair merger probability is

$$\frac{1}{N}\Bigl(\pi(0)^2 \sum_{j=1}^{m} b_j^2 + 2\,\pi(0) \sum_{r=1}^{m-1} \pi(r)\, b_r\Bigr) = \frac{\beta^2}{N} .$$

For an independent copy $B'$ of $B$, $\sum_j b_j^2+2\sum_{r=1}^{m-1}b_r\mathbb P(B>r)=\mathbb P(B=B')+2\mathbb P(B>B')=1$ by symmetry. Substituting $\pi(r)=\beta\mathbb P(B>r)$ therefore gives $\beta^2/N$ for one pair. Summing over pairs gives the leading term for $\ell$ lines, since two distinct pair collisions require two slot matches and together have probability $O(N^{-2})$ for fixed $\ell$.

It differs in general from the probability $\sum_j b_j^2 / N$ for two balls that are both relocated in the same step.
For $B$ uniform on $\{1, 2\}$ the values are $4/(9N)$ and $1/(2N)$; for $B = 1$ both are $1/N$. If $B = 2$ almost
surely, the residual-age chain is periodic and the averaging does not describe two lines started in the same
generation.

## Depends on

- [Multinomial distribution](../../../../../Probability/distributions/discrete/multinomial-laws-and-agreement-coupled-labellings/multinomial-distribution/multinomial.md)
- [Space-time urn for the weak seed bank](../weak-seed-bank-urn.md)
- [Configuration and ancestor count in the weak seed bank](../weak-seed-bank-configuration.md)
- [Stationary law of the configuration process without mergers](stationary-law-of-the-configuration-process.md)
- [One-step merger probability in the weak seed-bank model](one-step-merger-probability.md)

## Proof depends on

- [Mixed second moment of the multinomial distribution](../../../../../Probability/distributions/discrete/multinomial-laws-and-agreement-coupled-labellings/multinomial-distribution/sum-mul-mul-multinomial-real-of-ne.md)
- [Second factorial moment of the multinomial distribution](../../../../../Probability/distributions/discrete/multinomial-laws-and-agreement-coupled-labellings/multinomial-distribution/sum-mul-sub-one-multinomial-real.md)

## Sources

- I. Kaj, S. M. Krone and M. Lascoux, "Coalescent theory for seed bank models", Journal of Applied Probability 38 (2001), 285–300, <https://doi.org/10.1239/jap/996986745>; author preprint dated 22 September 2000, Section 2, equation (8) (the average $\beta_1^2 \binom{\ell}{2}$ of $\rho$ over the stationary law).
- J. Blath, A. González Casanova, N. Kurt and M. Wilke-Berenguer, "A new coalescent for seed-bank models", Annals of Applied Probability 26 (2016), 857–891, <https://doi.org/10.1214/15-AAP1106>, preprint <https://arxiv.org/abs/1411.4747>, Section 1 (the resulting rate factor $\beta^2 = 1/(\mathbb E B)^2$).
