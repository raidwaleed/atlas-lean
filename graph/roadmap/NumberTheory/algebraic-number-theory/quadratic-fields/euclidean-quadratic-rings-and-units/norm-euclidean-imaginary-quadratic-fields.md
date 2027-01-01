# Norm-Euclidean imaginary quadratic fields

Let $d$ be a negative squarefree integer, let $K = \mathbb{Q}(\sqrt{d}) \subseteq \mathbb{C}$, and let $\mathcal{O}_K$ be its [ring of integers](../../number-fields-embeddings/ring-of-integers.md). For $x \in K$ let $N(x) = x \overline{x}$ be the norm of $x$, where $\overline{x}$ is the complex conjugate. The field $K$ is called norm-Euclidean if for all $a, b \in \mathcal{O}_K$ with $b \ne 0$ there is a $q \in \mathcal{O}_K$ with $N(a - bq) < N(b)$.

Then $K$ is norm-Euclidean if and only if

$$
d \in \{-1, -2, -3, -7, -11\}.
$$

## Expansion

Since $N(x) = |x|^2$ is multiplicative and every element of $K$ is a quotient of elements of $\mathcal{O}_K$, the field $K$ is norm-Euclidean if and only if every $z \in K$ has a distance less than $1$ from some element of $\mathcal{O}_K$.

Let first $d \not\equiv 1 \pmod 4$. Then $\mathcal{O}_K = \mathbb{Z}[\sqrt{d}]$. Rounding the two coordinates of $z$ gives an element $q$ with $|z - q|^2 \le (1 + |d|)/4$, which is less than $1$ for $d = -1$ and $d = -2$. For $z = (1 + \sqrt{d})/2$ every $q \in \mathcal{O}_K$ satisfies $|z - q|^2 \ge (1 + |d|)/4$, which is at least $1$ for $|d| \ge 3$.

Let now $d \equiv 1 \pmod 4$. Then the elements of $\mathcal{O}_K$ are the numbers $m + n(1 + \sqrt{d})/2$ with $m, n \in \mathbb{Z}$. For a given $z$ choose first $n$ and then $m$, so that the imaginary part of $z - q$ has absolute value at most $\sqrt{|d|}/4$ and its real part has absolute value at most $1/2$. This gives $|z - q|^2 \le 1/4 + |d|/16$, which is less than $1$ for $|d| < 12$, that is, for $d = -3$, $-7$ and $-11$. For $z = (1 + \sqrt{d})/4$ and every $q \in \mathcal{O}_K$ the real part of $z - q$ has absolute value at least $1/4$ and the imaginary part at least $\sqrt{|d|}/4$. So $|z - q|^2 \ge (1 + |d|)/16$, which is at least $1$ for $|d| \ge 15$, and these are all the remaining values of $d$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the book of Hardy and Wright for the imaginary quadratic fields that are Euclidean with respect to the norm, compare the definition and the list with it and give the place.

## Depends on

- [Integral closure of ℤ in a field and the ring of integers of a number field](../../number-fields-embeddings/ring-of-integers.md)
- [The imaginary quadratic field $\mathbb{Q}(\sqrt{-D})$](../../../quadratic-forms-sums-of-squares/binary-quaternary-forms/binary-quadratic-forms/imaginary-quadratic-field.md), for $D = -d$

## Proof depends on

- [The ring of integers of a quadratic field](../ideals-and-orders-in-quadratic-fields/quadratic-orders-over-the-integers/mem-integral-closure-iff-of-sq-eq.md)

## Related topics

- [Norm division for the half-integral imaginary orders](half-integral-norm-division.md)
- [Euclidean division in the Gaussian integers](../../../../RingTheory/factorization-domains/euclidean-domains/gaussian-euclidean.md)
- [Three Heegner integer rings have no Euclidean division function](three-heegner-rings-not-euclidean.md)
- [Norm-Euclidean real quadratic rings](real-quadratic-norm-division.md)

## Sources

- G. H. Hardy and E. M. Wright, *An Introduction to the Theory of Numbers*, 6th ed., Oxford University Press, 2008 (not read; unverified).
- F. Lemmermeyer, "The Euclidean algorithm in algebraic number fields", *Expositiones Mathematicae* 13 (1995), 385–416 (not read; unverified).
