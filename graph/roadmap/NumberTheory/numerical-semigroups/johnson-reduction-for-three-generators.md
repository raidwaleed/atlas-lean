# Johnson's reduction for three generators

For positive integers $a, b, c$ with $\gcd(a, b, c) = 1$ let $F(a, b, c)$ be the largest integer that is not of the form $xa + yb + zc$ with integers $x, y, z \ge 0$. So $F(a, b, c) = -1$ if one of the three numbers is $1$.

Let $a, b, c$ be such integers, and put

$$d_1 = \gcd(b, c), \qquad d_2 = \gcd(a, c), \qquad d_3 = \gcd(a, b).$$

Then there are positive integers $a', b', c'$ with

$$a = d_2 d_3 a', \qquad b = d_1 d_3 b', \qquad c = d_1 d_2 c',$$

any two of $a', b', c'$ are coprime, and

$$F(a, b, c) + a + b + c = d_1 d_2 d_3 \bigl( F(a', b', c') + a' + b' + c' \bigr).$$

## Expansion

Any two of $d_1, d_2, d_3$ are coprime, since $\gcd(a, b, c) = 1$; this gives $a', b', c'$. Let $d \ge 1$ be coprime to $a$. Each integer can be written in exactly one way as $xa + yd$ with $0 \le x < d$, and it is a combination of $a, db, dc$ with coefficients $\ge 0$ if and only if $y$ is a combination of $a, b, c$ with coefficients $\ge 0$. So $F(a, db, dc) = d F(a, b, c) + (d - 1) a$, which means that $F + a + b + c$ is multiplied by $d$ when $b$ and $c$ are replaced by $db$ and $dc$. Use this three times, for the factors $d_1$, $d_2$ and $d_3$ and the three pairs of generators. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Johnson's article for the reduction of the problem for three numbers to numbers that are coprime in pairs, compare the statement with it and give the place.

## Depends on

- [Frobenius](basic/frobenius.md)

## Proof depends on

- [Beck–Kifer reduction by a common factor of all generators but the first](generalized-frobenius-numbers-of-triangular-numb/is-gen-frobenius-number-cons-mul-of-gcd.md), with $s = 0$ when the two unscaled generators are coprime; the argument by residue classes above does not need this last condition

## Sources

- S. M. Johnson, “A linear diophantine problem”, *Canadian Journal of Mathematics* 12 (1960), 390–398 (not read; unverified).
