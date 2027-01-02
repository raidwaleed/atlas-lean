# Reciprocal frequency under maternal transmission

Let $w_I,w_U>0$, $0\le\mu<1$, $A=(1-\mu)w_I$ and $B=w_I-w_U$.
Start the maternal-transmission recurrence $c_{t+1}=F(c_t)$ at
$0<c_0\le 1$. Then $c_t>0$ for every integer $t\ge 0$, and the
reciprocal frequencies satisfy the first-order affine recurrence

$$
\frac{1}{c_{t+1}}=\frac{w_U}{A}\frac{1}{c_t}+\frac{B}{A}
\qquad (t\ge 0).
$$

## Depends on

- [Female infection frequency under maternal transmission](maternal-transmission-map.md)
- [First-order affine recurrence](../../../../Algebra/algebraic-identities/first-order-affine-recurrences/is-affine-recurrence.md)
- [An ordered field](../../../../SetTheory/number-systems/order-completeness-of-the-real-line/ordered-field.md)
- [Closed order intervals](../../../../Order/intervals-and-graded-orders/intervals-as-sets/closed-order-intervals/closed-order-intervals.md)

## Proof depends on

- [Frequency bounds and endpoints under maternal transmission](maternal-transmission-bounds.md)
- [Reciprocal coordinates for a fractional recurrence](reciprocal-coordinates-for-a-fractional-recurrence.md)
- [Order compatibility for semirings](../../../../Algebra/ordered-algebraic-structures/ordered-rings-and-fields/order-compatibility-for-semirings/statement.md), for multiplication by a nonnegative real.

## Expansion

First use induction to keep $0<c_t\le1$ at all times. Identify the denominator with $w_U+B c_t$ before taking reciprocals. The sign of $B$ is immaterial.

## Sources

- The [maternal-transmission model](maternal-transmission-map.md) defines
  the frequency sequence. The recurrence for its reciprocals is derived here.
