# Reciprocal coordinates for a fractional recurrence

Let $K$ be a field, $a,b,d\in K$ with $a\ne0$, and $x:\mathbb N\to K$ a sequence with $x_n\ne0$ for every $n$. The following are equivalent:

1. For every $n$, $b+d x_n\ne0$ and $x_{n+1}=a x_n/(b+d x_n)$.
2. The sequence $y_n=1/x_n$ satisfies the affine recurrence

    $$
    y_{n+1}=\frac ba y_n+\frac da\qquad(n\in\mathbb N).
    $$

In particular the affine equation forces the nonvanishing of the denominators in the first condition. No sign condition on $d$ is needed.

## Depends on

- [Field](../../../../Algebra/rings-and-fields/field.md)
- [First-order affine recurrence](../../../../Algebra/algebraic-identities/first-order-affine-recurrences/is-affine-recurrence.md)

## Proof depends on

- Clearing a nonzero denominator (Mathlib, `eq_div_iff` and `div_eq_iff`).

## Expansion

Compare both equations with $x_{n+1}(b+d x_n)=a x_n$. For the reverse direction, rule out $b+d x_n=0$ before dividing by it.

## Sources

- The statement and argument are derived here.
