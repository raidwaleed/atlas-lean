# Over a field the last remainder is a scalar multiple of the gcd

Let $K$ be a field and let $f,g\in K[X]$ be nonzero with $\deg f\ge\deg g$. Let $D$ be their monic greatest common divisor: the monic polynomial that divides both $f$ and $g$ and is divisible by every common divisor of $f$ and $g$. Let $F_1=f,F_2=g,\ldots,F_k$ be a [polynomial remainder sequence](remainder-sequence.md) for $f$ and $g$, with $k\ge2$. Then $F_k$ is a nonzero scalar multiple of $D$, so $\deg D=\deg F_k$ and $D$ is $F_k$ divided by its leading coefficient. For $k=2$ this says that $g$ divides $f$ and $D$ is $g$ divided by its leading coefficient.

## Depends on

- [Field](../../../../rings-and-fields/field.md)
- [Polynomials in one variable over a semiring](../../polynomial-ring.md)
- [Polynomial remainder sequences up to scalar factors](remainder-sequence.md)

## Proof depends on

- [Polynomial remainder sequences up to scalar factors](remainder-sequence.md)
- [Natural degree of a product](../../natural-degree-of-a-product/statement.md)

## Expansion

A good expansion compares the statement with the identification of the last remainder in Brown and Traub, §3, p. 506 (not read; unverified), and gives its own page to the fact that two consecutive pairs of the sequence have the same common divisors.

## Sources

- W. S. Brown and J. F. Traub, *On Euclid’s Algorithm and the Theory of Subresultants*, *Journal of the ACM* 18 (October 1971), 505–514, §3, p. 506 (not read; unverified), for the last remainder of a remainder sequence up to a scalar factor. The statement in this form and its proof are derived here.
