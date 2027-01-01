# Generator and check polynomials of cyclic codes

Let $\mathbb{F}_q$ be a finite field and let $n \ge 1$ be an integer, which may be divisible by the characteristic of $\mathbb{F}_q$. A [linear code](../../linear-codes/linear-code.md) $C \subseteq \mathbb{F}_q^n$ is *cyclic* if $(c_{n-1}, c_0, \dots, c_{n-2}) \in C$ for every $(c_0, c_1, \dots, c_{n-1}) \in C$, where the shifted word is the word itself if $n = 1$. Identify the word $(c_0, \dots, c_{n-1})$ with the class of the polynomial $\sum_{0 \le i < n} c_i x^i$ in the ring $R = \mathbb{F}_q[x] / (x^n - 1)$.

Then the cyclic codes of length $n$ over $\mathbb{F}_q$ are exactly the ideals of $R$. For every cyclic code $C$ there is exactly one polynomial $g \in \mathbb{F}_q[x]$ with leading coefficient $1$ that divides $x^n - 1$ in $\mathbb{F}_q[x]$ and whose class generates the ideal $C$; it is called the *generator polynomial* of $C$. With $h = (x^n - 1)/g$, the *check polynomial* of $C$, the following hold:

- the dimension of $C$ over $\mathbb{F}_q$ is $n - \deg g = \deg h$;
- a polynomial $c \in \mathbb{F}_q[x]$ has its class in $C$ if and only if $g$ divides $c$, and also if and only if $x^n - 1$ divides $c h$.

The code $C = \{0\}$ has the generator polynomial $x^n - 1$, and $C = \mathbb{F}_q^n$ has the generator polynomial $1$.

## Expansion

The cyclic shift of a word is the multiplication of its class by $x$. So a linear code is cyclic if and only if it is closed under multiplication by $x$, which means that it is an ideal. The polynomials whose class lies in $C$ form an ideal of $\mathbb{F}_q[x]$ that contains $x^n - 1$; it has exactly one generator $g$ with leading coefficient $1$, and $g$ divides $x^n - 1$. Each element of $C$ is the class of exactly one polynomial $g f$ with $f = 0$ or $\deg f < n - \deg g$, which gives the dimension. Finally $g$ divides $c$ if and only if $gh = x^n - 1$ divides $ch$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the book of MacWilliams and Sloane for the generator polynomial and the check polynomial of a cyclic code, compare the statement with it, in particular whether the length is assumed to be coprime to the characteristic, and give the place.

## Depends on

- [Linear code](../../linear-codes/linear-code.md)

## Proof depends on

- [Monic generator of a nonzero polynomial ideal over a field](../../../../Algebra/polynomials/univariate-polynomial-arithmetic/monic-generator-of-a-polynomial-ideal.md)
- [Degree gives Euclidean division over a field](../../../../Algebra/polynomials/univariate-polynomial-arithmetic/euclidean-division-over-a-field.md)

## Related topics

- [CRC codewords are multiples of the generator](../../cyclic-redundancy-checks/dvd-encode.md)

## Sources

- F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, North-Holland, 1977 (not read; unverified).
