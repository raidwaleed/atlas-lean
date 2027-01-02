# Acyclic list segments of a given length

Let $\mathcal L$ be a set of *l-values*. A *value* is an l-value or $\mathit{nil}$, where $\mathit{nil}$ is not an l-value. A *heap* is a finite partial function from l-values to values. For $n \in \mathbb{N}$, values $a$ and $b$ and a heap $h$, the statement that $\mathrm{ls}^n(a, b)$ *holds* in $h$, where $n$ is the length of the list segment, is defined by recursion on $n$:

- $\mathrm{ls}^0(a, b)$ holds in $h$ when $a = b$ and $h$ is empty;
- $\mathrm{ls}^{n+1}(a, b)$ holds in $h$ when $a \ne b$ and there are a value $v$ and heaps $h_1$ and $h_2$ with disjoint domains such that $h = h_1 \cup h_2$, $a$ is an l-value, $h_1$ is the single cell at $a$ holding $v$, and $\mathrm{ls}^n(v, b)$ holds in $h_2$.

See [Satisfaction of symbolic heaps with list segments](satisfaction-of-symbolic-heaps-with-list-segments.md) for the use of these segments.

If $\mathrm{ls}^n(a, b)$ holds in $h$, the list segment is acyclic and its end $b$ is dangling, that is, $b$ is not an l-value at which $h$ is defined. This is not part of the formal statement.

## Sources

- J. Berdine, C. Calcagno and P. W. O'Hearn, "A decidable fragment of separation logic", *FSTTCS 2004*, LNCS 3328, Springer, 2004, pp. 97–109; extended version <https://jberdine.github.io/pub/2004_fsttcs.pdf>, Section 2 and Table 1.
