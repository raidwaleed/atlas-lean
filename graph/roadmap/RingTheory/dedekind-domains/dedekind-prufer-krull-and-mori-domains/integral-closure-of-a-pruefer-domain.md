# Integral closure of a Prüfer domain in an algebraic field extension

Let $D$ be a Prüfer domain, that is, an integral domain in which every nonzero finitely generated ideal is invertible. Let $K$ be the field of fractions of $D$, let $L$ be an algebraic field extension of $K$, of finite or infinite degree, and let $D'$ be the [integral closure](../../integral-extensions/algebraic-integers-ring.md) of $D$ in $L$. Then $D'$ is a Prüfer domain.

## Expansion

Let $\mathfrak{q}$ be a prime ideal of $D'$, let $\mathfrak{p} = \mathfrak{q} \cap D$ and let $B$ be the localization of $D'$ at $\mathfrak{q}$, inside $L$. By the characterisation of Prüfer domains by localizations, $D_{\mathfrak{p}}$ is a valuation domain, and it is enough to show for every nonzero $u \in L$ that $u \in B$ or $u^{-1} \in B$. Since $D_{\mathfrak{p}}$ is a valuation domain, $u$ is a root of a polynomial $a_n X^n + \dots + a_0$, $n \ge 1$, with coefficients in $D_{\mathfrak{p}}$, one of which is $1$. Put $b_{n+1} = 0$ and $b_i = b_{i+1} u + a_i$ for $i = n, \dots, 0$, so $b_0 = 0$. For $i \ge 1$ the elements $b_i$ and $b_i u$ are polynomials in $u$ and, by the equation for $u$, also polynomials in $u^{-1}$, with coefficients in $D_{\mathfrak{p}}$. It follows that they are integral over $D_{\mathfrak{p}}$, and so they lie in $B$. If $a_i = 1$, then $1 = b_i - b_{i+1} u$, so $b_i$ or $b_{i+1} u$ is a unit of the local ring $B$. In the first case $i \ge 1$ and $u = (b_i u) / b_i \in B$. In the second case $u^{-1} = b_{i+1} / (b_{i+1} u) \in B$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Gilmer's book for the integral closure of a Prüfer domain in an algebraic extension of its field of fractions, compare the statement with it and give the place.

## Depends on

- [The elements integral over a commutative ring form a subalgebra](../../integral-extensions/algebraic-integers-ring.md)
- [Finitely generated module](../../modules/finitely-generated-module.md)
- [Domain: a nontrivial ring in which nonzero elements can be cancelled](../../../Algebra/rings-and-fields/domain.md)

## Proof depends on

- [Prüfer domains and their localizations at prime ideals](pruefer-domains-and-localizations.md)
- [Integral closure commutes with localization](../../integral-extensions/krull-cohen-seidenberg-theory/integral-closure-commutes-with-localization.md)
- [Transitivity of integrality](../../integral-extensions/integrality-transitive.md)

## Sources

- R. Gilmer, *Multiplicative Ideal Theory*, Marcel Dekker, 1972 (not read; unverified).
- H. Prüfer, Untersuchungen über Teilbarkeitseigenschaften in Körpern, *Journal für die reine und angewandte Mathematik* 168 (1932), 1–36 (not read; unverified).
