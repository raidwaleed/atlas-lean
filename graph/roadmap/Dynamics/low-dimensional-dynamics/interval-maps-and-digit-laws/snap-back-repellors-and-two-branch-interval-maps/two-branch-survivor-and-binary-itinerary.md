# Binary itinerary on a two-branch survivor

Let $F:X\to X$ be a map of a set $X$ to itself, let $I_0,I_1\subseteq X$, and let $K$ be their [forward survivor](forward-survivor-of-two-branches.md) under $F$. The binary itinerary is the map $h$ from $K$ to the sequences in $\{0,1\}$ indexed by $j=0,1,\ldots$ whose $j$th entry is

$$
h(x)_j=\begin{cases}0&\text{if }F^j(x)\in I_0,\\1&\text{otherwise,}\end{cases}
$$

where $F^0(x)=x$.

## Remarks

For $x\in K$ every $F^j(x)$ lies in $I_0\cup I_1$, so the entry is an $i\in\{0,1\}$ with $F^j(x)\in I_i$. It is the unique one when $I_0$ and $I_1$ are disjoint, for instance when they are disjoint compact subintervals for an interval map $F$.

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=323), AMS Graduate Studies in Mathematics 140, author's preliminary version, §11.7, p. 312, (11.58)–(11.59) in Theorem 11.23; §11.5, p. 302, (11.27) for the one-sided indexing.

## Related topics

- [The quadratic survivor beyond parameter four](../../finite-branch-interval-models/separated-quadratic-survivors.md)
