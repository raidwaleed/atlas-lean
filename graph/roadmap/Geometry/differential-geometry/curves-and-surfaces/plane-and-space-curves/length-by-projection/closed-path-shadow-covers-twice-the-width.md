# A closed plane path's shadow travels at least twice its width

Let $a<b$ and let $c:[a,b]\to\mathbb R^2$ be continuous with $c(a)=c(b)$. For $u\in\mathbb R^2$ put $h_u(t)=u\cdot c(t)$. Then the total variation of $h_u$ on $[a,b]$, allowing $+\infty$, is at least

$$
2\,w_{c([a,b])}(u),
$$

twice the [directional width](../../../../discrete-geometry/packings-and-coverings/universal-planar-covers/lebesgue-s-universal-covering-problem/width-and-minimal-covers/directional-width.md) of the trace $c([a,b])$ in direction $u$.

## Expansion

The continuous function $h_u$ takes its minimum at some $t_0$ and its maximum at some $t_1\ne t_0$. These two parameters divide the loop into two portions: one between them, and one that passes through the common endpoint $c(a)=c(b)$. On each portion $h_u$ goes from one extreme value to the other, so each contributes at least one width to the total variation.

## Depends on

- [Directional width](../../../../discrete-geometry/packings-and-coverings/universal-planar-covers/lebesgue-s-universal-covering-problem/width-and-minimal-covers/directional-width.md)
- [Function of bounded variation on a set](../../../../../MeasureTheory/real-functions/bounded-variation-and-total-variation/bounded-variation-on.md)

## Proof depends on

None.

## Sources

The lemma is derived here.
