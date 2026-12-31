# Reduction of indefinite binary quadratic forms of nonsquare discriminant

Let $D$ be a positive integer that is not a square. In this page a form is a triple $(a, b, c)$ of integers with $b^2 - 4ac = D$; it stands for $a x^2 + b x y + c y^2$. Since $D$ is not a square, $a$ and $c$ are not $0$. A form $(a, b, c)$ is **reduced** if

$$
0 < b < \sqrt{D} \qquad \text{and} \qquad \sqrt{D} - b < 2|a| < \sqrt{D} + b .
$$

For a form $f = (a, b, c)$ put

$$
\rho(f) = \Bigl( c,\ r,\ \frac{r^2 - D}{4c} \Bigr) ,
$$

where $r$ is the integer with $r \equiv -b \pmod{2c}$ and $-|c| < r \le |c|$ if $|c| > \sqrt{D}$, and with $r \equiv -b \pmod{2c}$ and $\sqrt{D} - 2|c| < r < \sqrt{D}$ if $|c| < \sqrt{D}$. In both cases there is exactly one such $r$. Then:

1. $\rho(f)$ is a form, and it is properly equivalent to $f$.
2. There are only finitely many reduced forms.
3. For every form $f$ there is an integer $k \ge 0$ such that $\rho^k(f)$, the result of $k$ applications of $\rho$, is reduced.
4. The map $\rho$ permutes the reduced forms. So for each reduced form $f$ there is an integer $l \ge 1$ with $\rho^l(f) = f$, and the forms $f, \rho(f), \dots, \rho^{l-1}(f)$ are all reduced.

## Expansion

The matrix with the columns $(0, 1)$ and $(-1, (r + b)/(2c))$ has determinant $1$ and takes $f$ to $\rho(f)$, which gives the first claim. If $(a, b, c)$ is reduced, then $4ac = b^2 - D$ is negative and $b$ takes finitely many values, which gives the second claim. For the third claim, let $f = (a, b, c)$. If $|c| > \sqrt{D}$, the last coefficient of $\rho(f)$ has absolute value less than $|c|$. If $|c| < \sqrt{D}$ and $\rho(f)$ is not reduced, the same is true. So, as long as no reduced form is reached, the absolute values of the last coefficients decrease, which can happen only finitely often. For the fourth claim, a reduced form $(a, b, c)$ also satisfies $\sqrt{D} - b < 2|c| < \sqrt{D} + b$; this shows that its image under $\rho$ is reduced, and that $b$, and then $a$, can be recovered from the image. An injective map of a finite set to itself is a permutation. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the book of Buchmann and Vollmer for the reduction of indefinite forms and the cycles of reduced forms, compare the statement and the definition of a reduced form with it and give the place.

## Depends on

- [Proper equivalence of binary quadratic forms](properly-equivalent.md)
- [The first coefficient of a form of nonsquare discriminant is not zero](../composition-of-binary-quadratic-forms/fst-ne-zero-of-not-is-square.md)

## Proof depends on

- [Proper equivalence preserves the discriminant, primitivity and positive definiteness](../composition-of-binary-quadratic-forms/properly-equivalent-invariants.md)

## Sources

- J. Buchmann and U. Vollmer, *Binary Quadratic Forms: An Algorithmic Approach*, Springer, 2007 (not read; unverified).
