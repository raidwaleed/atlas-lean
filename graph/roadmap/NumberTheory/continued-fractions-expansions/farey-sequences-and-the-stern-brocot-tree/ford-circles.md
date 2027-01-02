# Ford circles

For a rational number $x = p/q$ in lowest terms, with an integer $p$ and an integer $q \ge 1$, the *Ford circle* $C(x)$ is the circle in the plane with centre $(p/q, \, 1/(2q^2))$ and radius $1/(2q^2)$. So it touches the horizontal axis at $(x, 0)$.

Let $x = p/q$ and $y = r/s$ be two different rational numbers in lowest terms, with $q, s \ge 1$. Then the open discs bounded by $C(x)$ and $C(y)$ are disjoint, and the two circles meet if and only if $|ps - qr| = 1$, in which case they have exactly one common point, at which they touch each other from outside.

## Expansion

The square of the distance of the two centres minus the square of the sum of the two radii is

$$\Bigl( \frac{p}{q} - \frac{r}{s} \Bigr)^2 + \Bigl( \frac{1}{2q^2} - \frac{1}{2s^2} \Bigr)^2 - \Bigl( \frac{1}{2q^2} + \frac{1}{2s^2} \Bigr)^2 = \frac{(ps - qr)^2 - 1}{q^2 s^2}.$$

As $x \ne y$, the integer $ps - qr$ is not $0$, so this number is at least $0$, and it is $0$ if and only if $|ps - qr| = 1$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Ford's article for the theorem on the circles that belong to two fractions, compare the statement with it, in particular the radius of the circles, and give the place.

## Depends on

None.

## Proof depends on

None.

## Related topics

- [Consecutive Farey fractions have determinant one](farey-sequences/det-eq-one.md)

## Sources

- L. R. Ford, "Fractions", *American Mathematical Monthly* 45 (1938), 586–601 (not read; unverified).
