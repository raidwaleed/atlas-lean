# Linear recurrences with constant coefficients in the field of formal Laurent series

Let $K$ be a field, let $d \ge 0$ be an integer and let $c_0, \dots, c_d \in K$ with $c_d \ne 0$. Let $f = (f_n)_{n \ge 0}$ be a sequence in $K$, and let $a_0, \dots, a_{d-1} \in K$. Then there is exactly one sequence $y = (y_n)_{n \ge 0}$ in $K$ with

$$\sum_{j=0}^{d} c_j\, y_{n+j} = f_n \quad (n \ge 0), \qquad y_i = a_i \quad (0 \le i < d).$$

Write sequences as formal power series, $y = \sum_{n \ge 0} y_n X^n$ and $f = \sum_{n \ge 0} f_n X^n$, and regard them as elements of the field $K((X))$ of [formal Laurent series](../../../../../RingTheory/formal-power-series/hahn-series/formal-laurent-series-basics/bounded-below-coefficients.md). In this field $\sum_{j=0}^{d} c_j X^{-j} \ne 0$ and

$$y = \frac{f + \sum_{j=1}^{d} c_j \sum_{i=0}^{j-1} a_i X^{i-j}}{\sum_{j=0}^{d} c_j X^{-j}}.$$

## Expansion

*Existence and uniqueness.* Since $c_d \ne 0$, the equation with index $n$ holds if and only if

$$y_{n+d} = c_d^{-1} \Bigl( f_n - \sum_{j=0}^{d-1} c_j\, y_{n+j} \Bigr),$$

so the terms $y_0, \dots, y_{d-1}$ determine all the others, one after the other, and may be chosen freely.

*The formula.* The coefficient of $X^{-d}$ in $q = \sum_{j=0}^{d} c_j X^{-j}$ is $c_d$, so $q \ne 0$. Let $E$ be the shift of sequences, $(Ey)_n = y_{n+1}$. The equations say that $\sum_{j=0}^{d} c_j\, E^j y = f$. For $0 \le j \le d$ the formula for the powers of the shift gives $E^j y = X^{-j} y - \sum_{i=0}^{j-1} a_i X^{i-j}$, because $y_i = a_i$ for $i < d$. Therefore

$$q\, y - \sum_{j=1}^{d} c_j \sum_{i=0}^{j-1} a_i X^{i-j} = f,$$

and division by $q$ gives the formula. This proof is not part of the statement.

- Source-check: look in Berg's book for the solution of linear difference equations with constant coefficients in the field of quotients of the ring of sequences, compare the statement with it and give the place.

## Depends on

- [Formal Laurent series](../../../../../RingTheory/formal-power-series/hahn-series/formal-laurent-series-basics/bounded-below-coefficients.md)
- [Coefficients of a power series in the Laurent series ring](../../../../../RingTheory/formal-power-series/hahn-series/formal-laurent-series-basics/including-power-series.md)
- [The fraction field of the power series ring over a field](../../../../../RingTheory/formal-power-series/hahn-series/formal-laurent-series-basics/field-of-fractions.md)

## Proof depends on

- [Shift and difference of a sequence in the field of formal Laurent series](shift-and-difference-in-the-laurent-series-field.md)

## Sources

- L. Berg, *Introduction to the Operational Calculus*, North-Holland, 1967 (not read; unverified).
