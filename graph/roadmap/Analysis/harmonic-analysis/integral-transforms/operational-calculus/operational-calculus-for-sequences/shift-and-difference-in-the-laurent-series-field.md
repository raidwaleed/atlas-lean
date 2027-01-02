# Shift and difference of a sequence in the field of formal Laurent series

Let $K$ be a field. Write a sequence $a = (a_n)_{n \ge 0}$ in $K$ as the formal power series $a = \sum_{n \ge 0} a_n X^n$. The product of two sequences is then their convolution, $(ab)_n = \sum_{i=0}^{n} a_i b_{n-i}$, and $Xa$ is the sequence $(0, a_0, a_1, \dots)$. Regard $K[[X]]$ as a subring of the field $K((X))$ of [formal Laurent series](../../../../../RingTheory/formal-power-series/hahn-series/formal-laurent-series-basics/bounded-below-coefficients.md), which is [its field of fractions](../../../../../RingTheory/formal-power-series/hahn-series/formal-laurent-series-basics/field-of-fractions.md), and elements of $K$ as constant series.

Let $E$ and $\Delta$ be the shift and the forward difference of sequences,

$$(Ea)_n = a_{n+1}, \qquad (\Delta a)_n = a_{n+1} - a_n \qquad (n \ge 0).$$

Then for every sequence $a$ in $K$ and every integer $k \ge 0$, in $K((X))$,

$$E^k a = X^{-k} \Bigl( a - \sum_{j=0}^{k-1} a_j X^j \Bigr),$$

$$\Delta^k a = (X^{-1} - 1)^k\, a - X^{-1} \sum_{j=0}^{k-1} (X^{-1} - 1)^{k-1-j}\, (\Delta^j a)_0,$$

where $(\Delta^j a)_0$ is the term of index $0$ of the sequence $\Delta^j a$, and the sums are $0$ for $k = 0$. In particular, if $a_0 = \dots = a_{k-1} = 0$, then $E^k a = X^{-k} a$ and $\Delta^k a = (X^{-1} - 1)^k\, a$.

## Expansion

*The shift.* The series $a - \sum_{j < k} a_j X^j$ is $\sum_{n \ge k} a_n X^n$. Its product with $X^{-k}$ is $\sum_{n \ge 0} a_{n+k} X^n$, which is $E^k a$.

*The difference.* Put $D = X^{-1} - 1$. By the first formula with $k = 1$, every sequence $b$ satisfies $\Delta b = Eb - b = Db - X^{-1} b_0$. For $k = 0$ the second formula reads $a = a$. If it holds for $k$, then, with $b = \Delta^k a$,

$$\Delta^{k+1} a = D\, \Delta^k a - X^{-1} (\Delta^k a)_0 = D^{k+1} a - X^{-1} \sum_{j=0}^{k} D^{k-j}\, (\Delta^j a)_0,$$

which is the formula for $k + 1$.

*The particular case.* For $j < k$ the term $(\Delta^j a)_0$ is a linear combination of $a_0, \dots, a_j$, so it is $0$ if $a_0 = \dots = a_{k-1} = 0$. This proof is not part of the statement.

- Source-check: look in Berg's book for the shift and the difference of a sequence in the field of quotients of the ring of sequences, compare the statement with it and give the place.

## Depends on

- [Formal Laurent series](../../../../../RingTheory/formal-power-series/hahn-series/formal-laurent-series-basics/bounded-below-coefficients.md)
- [Coefficients of a power series in the Laurent series ring](../../../../../RingTheory/formal-power-series/hahn-series/formal-laurent-series-basics/including-power-series.md)
- [The fraction field of the power series ring over a field](../../../../../RingTheory/formal-power-series/hahn-series/formal-laurent-series-basics/field-of-fractions.md)

## Proof depends on

None.

## Sources

- L. Berg, *Introduction to the Operational Calculus*, North-Holland, 1967 (not read; unverified).
