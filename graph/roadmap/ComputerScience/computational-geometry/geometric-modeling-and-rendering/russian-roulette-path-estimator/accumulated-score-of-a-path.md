# Accumulated score of a path

Let $S$ be a set, let $T$ and $Q$ be real functions on $S \times S$, and let $E : S \to \mathbb{R}$. The *accumulated score* $Z$ of a finite list of states is defined by recursion on the list. It is $0$ for the empty list, $E(x)$ for the list with the single state $x$, and

$$
Z(x, y, \dots) = E(x) + \frac{T(x, y)}{Q(x, y)}\, Z(y, \dots)
$$

for a list that begins with $x, y$, where $(y, \dots)$ is the list without its first state. The quotient is $0$ by convention when $Q(x, y) = 0$.

## Remarks

For a list $x_0, \dots, x_N$ with $N \ge 0$ the score is the sum over its visits

$$
Z(x_0, \dots, x_N) = \sum_{k=0}^{N} W_k\, E(x_k), \qquad W_0 = 1, \quad W_{k+1} = W_k\, \frac{T(x_k, x_{k+1})}{Q(x_k, x_{k+1})},
$$

with the same convention for the quotient. Repeated states count once for each visit, and the last state counts too. This follows by induction on $N$ and is not part of the definition.

See [Mean of the roulette visit sum for signed emissions](roulette-mean-for-signed-emissions.md) for the mean of this score when the list is the path of a random walk that stops at random, and [Weighted emissions summed over paths of fixed length](weighted-emissions-over-paths-of-fixed-length.md) for the contribution of one visit.

## Sources

See the [roulette references](README.md#sources) for the conventions on weights, visits and emission.
