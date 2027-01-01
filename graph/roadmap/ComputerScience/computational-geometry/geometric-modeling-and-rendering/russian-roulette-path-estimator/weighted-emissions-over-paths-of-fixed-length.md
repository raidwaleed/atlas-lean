# Weighted emissions summed over paths of fixed length

Let $S$ be a finite set, $i \in S$, $E : S \to \mathbb{R}$, and let $T$ and $Q$ be real functions on $S \times S$ such that $T(x, y) = 0$ whenever $Q(x, y) = 0$. A quotient $T(x, y)/Q(x, y)$ with $Q(x, y) = 0$ is $0$ by convention. Then for every integer $n \ge 0$

$$
\sum_{\substack{x_0, \dots, x_n \in S \\ x_0 = i}} \ \prod_{k=0}^{n-1} Q(x_k, x_{k+1}) \ \prod_{k=0}^{n-1} \frac{T(x_k, x_{k+1})}{Q(x_k, x_{k+1})} \ E(x_n) = (T^n E)(i),
$$

where $T^n$ is the power of $T$ as a matrix on $S \times S$. For $n = 0$ both products are $1$ and both sides are $E(i)$.

## Remarks

Let $Q(x, y)$ be the probability that the walk of [Termination of finite-state roulette](finite-state-roulette-termination.md) moves from $x$ to $y$. Then the first product is the probability that the walk from $i$ makes at least $n$ moves and that its first $n$ moves lead through $x_1, \dots, x_n$. So the left side is the mean of the emission at the state reached after $n$ moves, multiplied by the quotients $T/Q$ of these moves, and taken as $0$ on the paths that make fewer than $n$ moves; for $n = 0$ this is $E(i)$. This is not part of the formal statement.

See [Accumulated score of a path](accumulated-score-of-a-path.md) for the sum of the weighted emissions along one path, and [Mean of the roulette visit sum for signed emissions](roulette-mean-for-signed-emissions.md) for its mean.
