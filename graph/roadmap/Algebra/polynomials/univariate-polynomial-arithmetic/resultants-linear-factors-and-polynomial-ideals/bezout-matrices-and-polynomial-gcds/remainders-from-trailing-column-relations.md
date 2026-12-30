# Trailing-column coefficients give the negatives of polynomial remainders

Let $K$ be a field of characteristic zero, $P\in K[t]$ of degree
$n\ge1$, and $Q_1,\ldots,Q_r\in K[t]$ of degree at most $n$, with
$r\ge1$. Suppose $D$ is a monic common divisor of these polynomials
of degree $0\le k<n$.

Stack the Bézout matrices $B(P,Q_s)$ vertically, each in the basis
$1,t,\ldots,t^{n-1}$. Thus in block $s$, the entry in row $u$ and
column $j$ is the coefficient of $t^{u-1}x^{j-1}$ in
$(P(t)Q_s(x)-P(x)Q_s(t))/(t-x)$. Suppose the columns $c_{k+1},\ldots,c_n$
are linearly independent and

$$
c_i=\sum_{j=k+1}^n h_{ji}c_j\qquad(1\le i\le k).
$$

Then for every $k+1\le j\le n$ the remainder of $t^{j-1}$ on division
by $D$ is

$$
\operatorname{rem}_D(t^{j-1})=-\sum_{i=1}^k h_{ji}\,t^{i-1}.
$$

For $k=0$ the common divisor is $1$ and all the remainders are zero.

## Depends on

- [Field](../../../../rings-and-fields/field.md)
- [Polynomials in one variable](../../polynomial-ring.md)
- [Bézout matrix in a chosen basis](definition.md)
- [Linearly independent family](../../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/bases/linear-independent.md)

## Proof depends on

- [Degree gives Euclidean division over a field](../../euclidean-division-over-a-field.md)
- [Uniqueness of quotient and remainder for a monic divisor](../../monic-division-uniqueness.md)

## Expansion

Separate the common factor in the row polynomials from the use of
linear independence after taking remainders coordinatewise.

## Sources

The formula for all trailing columns is derived here from the defining
Bézout quotient and the stated column hypotheses.
