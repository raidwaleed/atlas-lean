# Satisfaction of symbolic heaps with list segments

Let $V$ be a set of variables. Let $\mathcal L$ be a set of *l-values*. A *value* is an l-value or $\mathit{nil}$, where $\mathit{nil}$ is not an l-value. A *heap* is a finite partial function from l-values to values. A *stack* is a map $s$ from $V$ to values, and a *state* is a pair $(s, h)$ of a stack $s$ and a heap $h$. In a stack $s$, the value of the expression $\mathit{nil}$ is $\mathit{nil}$ and the value of a variable $x$ is $s(x)$.

For the formulas of [symbolic heaps with list segments](symbolic-heaps-with-list-segments.md) over $V$:

- $E = E'$ holds in $s$ when $E$ and $E'$ have the same value in $s$, and $E \ne E'$ holds in $s$ when their values differ;
- $E \mapsto E'$ holds in $(s, h)$ when the value of $E$ is an l-value and $h$ is the single cell at this l-value holding the value of $E'$;
- $\mathrm{ls}(E, E')$ holds in $(s, h)$ when, for some $n \in \mathbb{N}$, the [list segment](acyclic-list-segments-of-a-given-length.md) $\mathrm{ls}^n(a, b)$ holds in $h$, where $a$ and $b$ are the values of $E$ and $E'$;
- $\mathrm{emp}$ holds in $(s, h)$ when $h$ is empty;
- $S \ast \Sigma$, for a simple spatial formula $S$ and a spatial formula $\Sigma$, holds in $(s, h)$ when there are heaps $h_1$ and $h_2$ with disjoint domains such that $h = h_1 \cup h_2$, $S$ holds in $(s, h_1)$ and $\Sigma$ holds in $(s, h_2)$.

The state $(s, h)$ *satisfies* the symbolic heap $\Pi \mid \Sigma$ when every equation and disequation of $\Pi$ holds in $s$ and $\Sigma$ holds in $(s, h)$.

See [Valid entailments between symbolic heaps with list segments](valid-entailments-between-symbolic-heaps-with-list-segments.md) for entailments.

## Remarks

The same clauses define satisfaction when the values form any set that contains $\mathcal L$ and $\mathit{nil}$, where $\mathit{nil} \notin \mathcal L$, so that there may be values that are neither an l-value nor $\mathit{nil}$; the list segments are then defined by the same recursion over these values, and an entailment is valid when every state over these values that satisfies the antecedent satisfies the consequent. This is not part of the definition.

## Sources

- J. Berdine, C. Calcagno and P. W. O'Hearn, "A decidable fragment of separation logic", *FSTTCS 2004*, LNCS 3328, Springer, 2004, pp. 97–109; extended version <https://jberdine.github.io/pub/2004_fsttcs.pdf>, Section 2 and Table 1.
