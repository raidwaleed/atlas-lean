# Automorphs of a primitive binary quadratic form and Pell's equation

Let $a, b, c$ be integers with $\gcd(a, b, c) = 1$, let $f(x, y) = a x^2 + b x y + c y^2$, and let $D = b^2 - 4ac$. A proper automorph of $f$ is a matrix $\begin{pmatrix} p & q \\ r & s \end{pmatrix} \in \mathrm{SL}_2(\mathbb{Z})$ with $f(px + qy, rx + sy) = f(x, y)$. The map

$$
(t, u) \longmapsto \gamma(t, u) =
\begin{pmatrix} \frac{t - bu}{2} & -cu \\ au & \frac{t + bu}{2} \end{pmatrix}
$$

is a bijection from the set of pairs of integers $(t, u)$ with $t^2 - D u^2 = 4$ onto the set of proper automorphs of $f$. For two such pairs,

$$
\gamma(t, u)\, \gamma(t', u') = \gamma\Bigl( \frac{t t' + D u u'}{2}, \frac{t u' + t' u}{2} \Bigr) .
$$

No condition is made on $D$, which may be negative, zero or a square.

## Expansion

Write the condition for a proper automorph as an equation between the symmetric matrix of $f$, the matrix of the automorph and its inverse transposed. It is equivalent to the three equations $a(s - p) = br$, $aq = -cr$ and $c(s - p) = -bq$, which say that $(r, s - p, -q)$ is a multiple of $(a, b, c)$; the factor $u$ is an integer because $\gcd(a, b, c) = 1$. With $t = p + s$, the condition $ps - qr = 1$ becomes $t^2 - Du^2 = 4$. Conversely, this equation implies that $t$ and $bu$ have the same parity. For the product, $\gamma(t, u)$ is $t/2$ times the identity plus $u/2$ times a fixed matrix whose square is $D$ times the identity. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the book of Buchmann and Vollmer for the description of the automorphisms of a form by the solutions of Pell's equation, compare the statement and the signs with it and give the place.

## Depends on

- [Substitution of a matrix into a binary quadratic form](substitute.md)

## Proof depends on

None.

## Sources

- J. Buchmann and U. Vollmer, *Binary Quadratic Forms: An Algorithmic Approach*, Springer, 2007 (not read; unverified).
- D. Zagier, *Zetafunktionen und quadratische Körper*, Springer, 1981 (not read; unverified).
