# Normality and uniform distribution modulo one

Let $b \ge 2$ be an integer and $x$ a real number. For a real number $t$ let $\{t\} = t - \lfloor t \rfloor$. Then $x$ is [normal](is-normal-in-base.md) in base $b$ if and only if the sequence $(b^n x)_{n \ge 0}$ is uniformly distributed modulo one, that is,

$$
\lim_{N \to \infty} \frac{1}{N}\, \bigl| \{ n : 0 \le n < N,\ \alpha \le \{b^n x\} < \beta \} \bigr| = \beta - \alpha \qquad \text{for all real } \alpha, \beta \text{ with } 0 \le \alpha < \beta \le 1.
$$

## Expansion

Let $a_0, a_1, \dots$ be the digits of $x$ in base $b$ after the radix point. For a word $w_0, \dots, w_{k-1}$ of digits of length $k \ge 0$ put $W = \sum_{0 \le j < k} w_j b^{k-1-j}$, with $W = 0$ for the empty word. Then $a_{n+j} = w_j$ for all $j < k$ if and only if $W / b^k \le \{b^n x\} < (W + 1)/b^k$. So normality is the condition of uniform distribution for the intervals with the ends $W/b^k$ and $(W+1)/b^k$, where $k \ge 0$ and $0 \le W < b^k$. This gives one direction. Conversely, let $x$ be normal, let $0 \le \alpha < \beta \le 1$ and $k \ge 1$, and let $J$ be the set of the real numbers $t$ with $\alpha \le t < \beta$. The union of the intervals of length $b^{-k}$ of this form that are contained in $J$ has length at least $\beta - \alpha - 2 b^{-k}$, and the union of those that meet $J$ has length at most $\beta - \alpha + 2 b^{-k}$. So the lower and the upper limit of the proportions for $J$ differ from $\beta - \alpha$ by at most $2 b^{-k}$. This holds for every $k$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the book of Kuipers and Niederreiter for the theorem on normal numbers and uniform distribution, compare the statement with it and give the place.

## Depends on

- [Normal numbers](is-normal-in-base.md)
- [Base-$b$ digits of a real number](digit-seq.md)

## Proof depends on

None.

## Related topics

- [Weyl's equidistribution criterion](../weyl-criterion.md)

## Sources

- L. Kuipers and H. Niederreiter, *Uniform Distribution of Sequences*, John Wiley & Sons, 1974 (not read; unverified).
