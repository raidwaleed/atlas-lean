# Davison's bound for three generators

Let $a, b, c$ be positive integers with $\gcd(a, b, c) = 1$, and let $F$ be the largest integer that is not of the form $xa + yb + zc$ with integers $x, y, z \ge 0$; so $F = -1$ if one of the three numbers is $1$. Then

$$F \ge \sqrt{3abc} - a - b - c.$$

## Expansion

For each residue class modulo $c$ consider the pairs $(x, y)$ of integers $\ge 0$ for which $xa + yb$ lies in the class, and choose the one for which $xa + yb$ is smallest, and among these the one with the smallest $x$. The set $L$ of the $c$ chosen pairs contains with $(x, y)$ all $(x', y')$ with $0 \le x' \le x$ and $0 \le y' \le y$. Among the pairs with $x, y > 0$ there is at most one that is not in $L$ although $(x - 1, y)$ and $(x, y - 1)$ are in $L$. Such a missing pair represents zero modulo $c$: otherwise the chosen pair of its class has a positive coordinate, and subtracting one in that coordinate from both pairs contradicts the choice of the corresponding predecessor. Two such pairs $(x, y)$ and $(x', y')$ with $x > x'$ would have $y < y'$, and then $(x - x', 0)$ and $(0, y' - y)$ would be different elements of $L$ in the same residue class. So $L$ consists of the integer points $(x, y)$ with $0 \le x < l$ and $0 \le y < h$, without those with $x \ge l - u$ and $y \ge h - v$, where $0 \le u < l$ and $0 \le v < h$; and $u = v = 0$ if nothing is left out. Put $A = la$, $B = hb$, $U = ua$ and $V = vb$. Then $AB - UV = abc$, and the largest value of $xa + yb$ on $L$, which is $F + c$, gives $F + a + b + c = A + B - m$ with $m = \min(U, V)$. Finally

$$(A + B - m)^2 - 3(AB - m^2) \ge \Bigl( \frac{A + B}{2} - 2m \Bigr)^2 \ge 0,$$

and $abc \le AB - m^2$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Davison's article for the lower bound for the Frobenius number of three integers, compare the statement with it, in particular whether the article uses the largest integer that is not representable with positive integer coefficients, and give the place.

## Depends on

- [Frobenius](basic/frobenius.md)

## Proof depends on

- [Brauer–Shockley formula for the Frobenius number](frobenius-numbers-of-compound-sequences/frobenius-eq-max-apery-sub.md), for $c \ge 2$; for $c = 1$ one has $L = \{(0, 0)\}$ and $F = -1$

## Related topics

- [Johnson's reduction for three generators](johnson-reduction-for-three-generators.md)

## Sources

- J. L. Davison, "On the linear diophantine problem of Frobenius", *Journal of Number Theory* 48 (1994), 353–363 (not read; unverified).
