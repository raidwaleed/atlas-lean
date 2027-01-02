# Skew polynomial rings over right Ore domains

A [domain](../../../rings-and-fields/domain.md) is here an associative ring with identity $1 \ne 0$, not necessarily commutative, in which $ab = 0$ implies $a = 0$ or $b = 0$. A domain $R$ is a *right Ore domain* if for all nonzero $a, b \in R$ there are nonzero $u, v \in R$ with $au = bv$.

Let $R$ be a right Ore domain, let $\sigma \colon R \to R$ be a ring automorphism, and let $\delta \colon R \to R$ be an additive map with $\delta(ab) = \sigma(a)\delta(b) + \delta(a)b$ for all $a, b \in R$. Let $T = R[x; \sigma, \delta]$ be the [skew polynomial ring](../../../../Combinatorics/riordan-arrays-transforms/ore-algebras-and-symbolic-integration/skew-polynomial-ore-ring.md), whose elements are the polynomials $\sum_i r_i x^i$ with coefficients $r_i \in R$ on the left, and in which $xa = \sigma(a)x + \delta(a)$ for all $a \in R$. Since $\sigma$ is injective, $T$ is a domain; this is stated on the page on the skew polynomial ring.

Then $T$ is a right Ore domain.

It is not enough that $\sigma$ is injective: for $R = \mathbb{Q}(t)$, $\sigma(t) = t^2$ and $\delta = 0$ one has $xT \cap txT = \{0\}$, so $T$ is not a right Ore domain.

## Expansion

For $n \ge 0$ let $T_n$ be the set of the elements of $T$ of degree at most $n$, together with $0$. Since $\sigma$ is an automorphism, $T_n$ is a free right $R$-module with the basis $1, x, \dots, x^n$: for $r \ne 0$ the element $x^i r$ has degree $i$ and the leading coefficient $\sigma^i(r)$, so coefficients on the right exist and are unique, by descending degree. Let $f, g \in T$ be nonzero and of degree at most $m$. For $u, v \in T_m$ the element $fu - gv$ lies in $T_{2m}$, and $(u, v) \mapsto fu - gv$ is a homomorphism of right $R$-modules from a free module of rank $2m + 2$ to one of rank $2m + 1$. A right Ore domain is contained in a division ring whose elements are right fractions of elements of $R$. By linear algebra over this division ring and with a common denominator, any $k + 1$ elements of the right $R$-module $R^k$ satisfy a nontrivial linear relation with coefficients in $R$ on the right. So there is $(u, v) \ne (0, 0)$ with $fu = gv$, and since $T$ is a domain, $u$ and $v$ are both nonzero. In the example, the coefficients of the elements of $xT$ lie in $\mathbb{Q}(t^2)$ and those of the elements of $txT$ in $t\,\mathbb{Q}(t^2)$, and these two sets have only $0$ in common. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the book of McConnell and Robson and in that of Goodearl and Warfield for the right Ore condition for skew polynomial rings over right Ore domains, compare the statement and the side on which the coefficients stand with them and give the places.

## Depends on

- [Domain: a nontrivial ring in which nonzero elements can be cancelled](../../../rings-and-fields/domain.md)
- [Univariate skew-polynomial Ore ring](../../../../Combinatorics/riordan-arrays-transforms/ore-algebras-and-symbolic-integration/skew-polynomial-ore-ring.md)

## Proof depends on

- [Left Ore condition and skew field of fractions](../../../../Combinatorics/riordan-arrays-transforms/ore-algebras-and-symbolic-integration/left-ore-condition-and-skew-fraction-field.md), applied to the ring with the multiplication in the reverse order, for the division ring of right fractions
- [Free module](../../../../LinearAlgebra/bases-and-dimension/free-module.md)

## Related topics

- [Skew polynomial rings over left Ore domains](skew-polynomial-rings-over-left-ore-domains.md)
- [Right Ore ring](../../../../GroupTheory/group-rings/ore-condition-for-group-algebras/is-ore-ring.md)

## Sources

- Ø. Ore, "Theory of non-commutative polynomials," *Ann. of Math.* (2) 34 (1933), 480–508 (not read; unverified).
- J. C. McConnell and J. C. Robson, *Noncommutative Noetherian Rings*, revised edition, Graduate Studies in Mathematics 30, American Mathematical Society, 2001 (not read; unverified).
- K. R. Goodearl and R. B. Warfield, Jr., *An Introduction to Noncommutative Noetherian Rings*, second edition, London Mathematical Society Student Texts 61, Cambridge University Press, 2004 (not read; unverified).
