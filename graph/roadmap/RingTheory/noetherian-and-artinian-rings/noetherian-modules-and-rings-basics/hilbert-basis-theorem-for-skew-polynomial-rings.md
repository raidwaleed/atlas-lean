# Hilbert basis theorem for skew polynomial rings of automorphism type

Let $R$ be a [ring with identity](../../../Algebra/rings-and-fields/ring-with-identity.md), not necessarily commutative, and let $\sigma$ be an automorphism of $R$ as a ring with identity. Let $R[X; \sigma]$ be the [skew polynomial ring](../../../Combinatorics/riordan-arrays-transforms/ore-algebras-and-symbolic-integration/skew-polynomial-ore-ring.md) whose elements are the polynomials $\sum_i a_i X^i$ with coefficients $a_i \in R$ on the left and whose multiplication satisfies

$$X a = \sigma(a) X \quad \text{for all } a \in R.$$

If $R$ is left Noetherian, that is, if every left ideal of $R$ is finitely generated, then $R[X; \sigma]$ is left Noetherian.

## Expansion

Let $J$ be a left ideal of $R[X; \sigma]$. For $n \ge 0$ let $L_n$ be the set that consists of $0$ and of the leading coefficients of the elements of $J$ of degree $n$; it is a left ideal of $R$. If $f \in J$ has the leading coefficient $a$, then $Xf$ has the leading coefficient $\sigma(a)$. So $\sigma(L_n) \subseteq L_{n+1}$, and the left ideals $\sigma^{-n}(L_n)$ of $R$ form an increasing chain. Since $R$ is left Noetherian, there is an $m \ge 0$ with $\sigma^{-n}(L_n) = \sigma^{-m}(L_m)$, that is, $L_n = \sigma^{n-m}(L_m)$, for all $n \ge m$. For each $n \le m$ choose a finite set $F_n$ of elements of $J$ of degree $n$ whose leading coefficients generate the left ideal $L_n$; it is empty if $L_n = 0$. For $n > m$ the leading coefficients of the polynomials $X^{n-m} f$ with $f \in F_m$ generate $L_n$. So from a nonzero element of $J$ of degree $n$ one can subtract a left linear combination of elements of $F_0 \cup \dots \cup F_m$ such that the difference is $0$ or has a smaller degree. By induction on the degree the finite set $F_0 \cup \dots \cup F_m$ generates $J$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the book of Goodearl and Warfield for the Hilbert basis theorem for skew polynomial rings, compare the statement with it, in particular the side on which the ring is Noetherian and the side of the coefficients, and give the place.

## Depends on

- [Ring with identity](../../../Algebra/rings-and-fields/ring-with-identity.md)
- [Univariate skew-polynomial Ore ring](../../../Combinatorics/riordan-arrays-transforms/ore-algebras-and-symbolic-integration/skew-polynomial-ore-ring.md), for $R[X; \sigma]$, which is the case $\delta = 0$ there

## Proof depends on

- [A module is Noetherian iff every increasing chain of submodules stabilizes](../noetherian-acc.md), for the chain of left ideals of $R$

## Related topics

- [Hilbert basis theorem: a polynomial ring over a commutative Noetherian ring is Noetherian](../hilbert-basis-theorem.md)

## Sources

- K. R. Goodearl and R. B. Warfield, Jr., *An Introduction to Noncommutative Noetherian Rings*, 2nd ed., London Mathematical Society Student Texts 61, Cambridge University Press, 2004 (not read; unverified).
- J. C. McConnell and J. C. Robson, *Noncommutative Noetherian Rings*, John Wiley & Sons, 1987 (not read; unverified).
