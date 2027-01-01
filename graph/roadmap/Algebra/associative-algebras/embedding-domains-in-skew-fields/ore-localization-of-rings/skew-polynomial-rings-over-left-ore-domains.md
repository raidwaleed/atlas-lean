# Skew polynomial rings over left Ore domains

A [domain](../../../rings-and-fields/domain.md) is here an associative ring with identity $1 \ne 0$, not necessarily commutative, in which $ab = 0$ implies $a = 0$ or $b = 0$. A domain $R$ is a *left Ore domain* if for all nonzero $a, b \in R$ there are nonzero $u, v \in R$ with $ua = vb$.

Let $R$ be a left Ore domain, let $\sigma \colon R \to R$ be an injective ring endomorphism with $\sigma(1) = 1$, and let $\delta \colon R \to R$ be an additive map with $\delta(ab) = \sigma(a)\delta(b) + \delta(a)b$ for all $a, b \in R$. Let $T = R[x; \sigma, \delta]$ be the [skew polynomial ring](../../../../Combinatorics/riordan-arrays-transforms/ore-algebras-and-symbolic-integration/skew-polynomial-ore-ring.md), whose elements are the polynomials $\sum_i r_i x^i$ with coefficients $r_i \in R$ on the left, and in which $xa = \sigma(a)x + \delta(a)$ for all $a \in R$. Since $\sigma$ is injective, $T$ is a domain; this is stated on the page on the skew polynomial ring.

Then $T$ is a left Ore domain.

## Expansion

For $n \ge 0$ let $T_n$ be the set of the elements of $T$ of degree at most $n$, together with $0$. It is a free left $R$-module with the basis $1, x, \dots, x^n$. Let $f, g \in T$ be nonzero and of degree at most $m$. For $u, v \in T_m$ the element $uf - vg$ lies in $T_{2m}$, and $(u, v) \mapsto uf - vg$ is a homomorphism of left $R$-modules from a free module of rank $2m + 2$ to one of rank $2m + 1$. A left Ore domain is contained in a division ring whose elements are left fractions of elements of $R$. By linear algebra over this division ring and with a common denominator, any $k + 1$ elements of the left $R$-module $R^k$ satisfy a nontrivial linear relation with coefficients in $R$ on the left. So there is $(u, v) \ne (0, 0)$ with $uf = vg$, and since $T$ is a domain, $u$ and $v$ are both nonzero. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the book of McConnell and Robson and in that of Goodearl and Warfield for the left Ore condition for skew polynomial rings over left Ore domains, compare the statement and the side on which the coefficients stand with them and give the places.

## Depends on

- [Domain: a nontrivial ring in which nonzero elements can be cancelled](../../../rings-and-fields/domain.md)
- [Univariate skew-polynomial Ore ring](../../../../Combinatorics/riordan-arrays-transforms/ore-algebras-and-symbolic-integration/skew-polynomial-ore-ring.md)
- [Left Ore condition and skew field of fractions](../../../../Combinatorics/riordan-arrays-transforms/ore-algebras-and-symbolic-integration/left-ore-condition-and-skew-fraction-field.md), for the left Ore condition

## Proof depends on

- [Left Ore condition and skew field of fractions](../../../../Combinatorics/riordan-arrays-transforms/ore-algebras-and-symbolic-integration/left-ore-condition-and-skew-fraction-field.md), for the division ring of left fractions
- [Free module](../../../../LinearAlgebra/bases-and-dimension/free-module.md)

## Related topics

- [Skew polynomial rings over right Ore domains](skew-polynomial-rings-over-right-ore-domains.md)
- [Right Ore ring](../../../../GroupTheory/group-rings/ore-condition-for-group-algebras/is-ore-ring.md)

## Sources

- Ø. Ore, "Theory of non-commutative polynomials," *Ann. of Math.* (2) 34 (1933), 480–508 (not read; unverified).
- J. C. McConnell and J. C. Robson, *Noncommutative Noetherian Rings*, revised edition, Graduate Studies in Mathematics 30, American Mathematical Society, 2001 (not read; unverified).
- K. R. Goodearl and R. B. Warfield, Jr., *An Introduction to Noncommutative Noetherian Rings*, second edition, London Mathematical Society Student Texts 61, Cambridge University Press, 2004 (not read; unverified).
