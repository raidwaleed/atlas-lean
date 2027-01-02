# Counting integers with a large powerful part

Let $N$ be a positive integer and $Y\ge 1$ a real number. For each positive
integer $m$, let $Q(m)$ be its powerful part, the product of the full prime
powers $p^{v_p(m)}$ for which $v_p(m)\ge 2$, with empty product $1$. Then

$$
\#\{m\in\{1,\ldots,N\}:Q(m)\ge Y\}\le \frac{6N}{\sqrt{Y}}.
$$

## Depends on

- [Powerful part of a natural number](../../../arithmetic-functions/special-integer-classes/powerful-and-power-free-numbers/powerful-and-k-full-numbers/powerful-part.md)

## Proof depends on

- [The powerful part of $m$ divides $m$](../../../arithmetic-functions/special-integer-classes/powerful-and-power-free-numbers/powerful-and-k-full-numbers/powerful-part-dvd.md)
- [Prime exponents of the powerful part](../../../arithmetic-functions/special-integer-classes/powerful-and-power-free-numbers/powerful-and-k-full-numbers/powerful-part-factorization.md)
- [Factorization criterion for $k$-full numbers](../../../arithmetic-functions/special-integer-classes/powerful-and-power-free-numbers/powerful-and-k-full-numbers/is-kfull-iff-factorization.md), with $k=2$.
- [Unique square–cube factorization of powerful numbers](powerful-square-cube-factorization.md)

## Expansion

Count multiples of $a^2b^3$ with $a^2b^3\ge Y$. For each $b$, keep the lower
cutoff on $a$ when bounding the sum of inverse squares. Then bound the sum of
$b^{-3/2}$ uniformly in $N$.

## Sources

The bound is derived here using the powerful part and square–cube factorization
linked above.
