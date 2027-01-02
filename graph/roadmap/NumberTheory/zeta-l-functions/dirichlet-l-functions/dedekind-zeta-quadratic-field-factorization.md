# Dedekind zeta function of a quadratic field as $\zeta(s) L(s, \chi_D)$

Let $K$ be a quadratic field of discriminant $D$, let $\zeta_K(s) = \sum_{\mathfrak{a}} N(\mathfrak{a})^{-s}$ be its
Dedekind zeta function, the sum running over the nonzero ideals $\mathfrak{a}$ of the ring of integers
$\mathcal{O}_K$ and $N(\mathfrak{a}) = \#(\mathcal{O}_K / \mathfrak{a})$ being the [absolute norm](../../../RingTheory/dedekind-domains/ideal-absolute-norm.md), and let $\chi_D(n) = \left(\frac{D}{n}\right)$ be the [Kronecker symbol](../../congruences/power-residues-reciprocity/kronecker-symbol-and-quadratic-characters/kronecker-sym.md). Then

$$\zeta_K(s) = \zeta(s) \, L(s, \chi_D) \qquad (\operatorname{Re} s > 1),$$

where $\zeta$ is the Riemann zeta function and $L(s, \chi_D) = \sum_{n \ge 1} \chi_D(n) n^{-s}$.

## Remarks

The source's claims beyond the statement above. The function $\chi_D$ is a [Dirichlet character modulo $|D|$](../../congruences/power-residues-reciprocity/kronecker-symbol-and-quadratic-characters/quadratic-dirichlet-character.md).

Kirschmer's Section 4.1 gives the identity above, for a quadratic field over $\mathbb{Q}$: for $\operatorname{Re} s > 1$ the Dedekind zeta function is the product over the nonzero prime ideals $\mathfrak{p}$ of $(1 - N\mathfrak{p}^{-s})^{-1}$ (Theorem 4.1.2), the $L$-series of the character is the product over the primes $p$ of $(1 - \chi(p) p^{-s})^{-1}$, where $\chi(p)$ is $0$, $-1$ or $1$ as $p$ ramifies, is inert or splits in the field, and the identity follows from the decomposition of the primes (equation (4.1.1)).

## Proof sketch

Let $\operatorname{Re} s > 1$. By [unique factorisation of ideals](../../../RingTheory/dedekind-domains/ideal-unique-factorization.md) and the multiplicativity of the [absolute norm](../../../RingTheory/dedekind-domains/ideal-absolute-norm.md), $\zeta_K(s)$ is the product over the nonzero prime ideals $\mathfrak{p}$ of $(1 - N(\mathfrak{p})^{-s})^{-1}$; these are the irreducible ideals, since in $\mathcal{O}_K$ [to contain is to divide](../../../RingTheory/dedekind-domains/characterizations-of-dedekind-domains/is-dedekind-domain-iff-contain-is-divide.md). The product converges absolutely, by the [summability of $N(\mathfrak{p})^{-\sigma}$ for $\sigma > 1$](dedekind-zeta-function-and-polar-density/summable-height-one-spectrum-abs-norm-rp.md), so its factors can be grouped by the prime number $p$ that $\mathfrak{p}$ contains.

By the [decomposition of $p$](../../algebraic-number-theory/quadratic-fields/ideals-and-orders-in-quadratic-fields/quadratic-field-prime-decomposition.md), the factors over $p$ have the product

- $(1 - p^{-s})^{-2}$ if $\chi_D(p) = 1$, from two prime ideals of norm $p$;
- $(1 - p^{-s})^{-1}$ if $\chi_D(p) = 0$, from one prime ideal of norm $p$;
- $(1 - p^{-2s})^{-1} = (1 - p^{-s})^{-1}(1 + p^{-s})^{-1}$ if $\chi_D(p) = -1$, from one prime ideal of norm $p^2$.

In each case this is $(1 - p^{-s})^{-1}(1 - \chi_D(p) p^{-s})^{-1}$. The product of the first factors over all $p$ is $\zeta(s)$, and that of the second factors is $L(s, \chi_D)$, since $\chi_D$ is completely multiplicative on the positive integers and takes only the values $0$, $1$ and $-1$ there.

## Sources

- C. L. Siegel, *Lectures on advanced analytic number theory*, notes by S. Raghavan, Tata Institute of
  Fundamental Research Lectures on Mathematics 23, Bombay (1961, reissued 1965),
  <https://www.math.tifr.res.in/~publ/ln/tifr23.pdf> (copy:
  <https://www-users.cse.umn.edu/~garrett/m/mfms/notes_2013-14/Siegel_AdvAnNoTh.pdf>), Chapter 2, §1,
  p. 67: "the trivial decomposition $\zeta_d(s) = \zeta(s) L_d(s)$", with $L_d(s) = \sum_n \left(\frac{d}{n}\right) n^{-s}$.
- M. Kirschmer, *Definite quadratic and hermitian forms with small class number*, Habilitationsschrift,
  RWTH Aachen University (2016), <http://www.math.rwth-aachen.de/~Markus.Kirschmer/papers/herm.pdf>,
  Section 4.1: Theorem 4.1.2 (Euler product of $\zeta_F$) and equation (4.1.1), $L_K(\chi, s) = \zeta_F(s) / \zeta_K(s)$
  for $\operatorname{Re} s > 1$, for a quadratic extension $F$ of a totally real field $K$ and the nontrivial character
  $\chi$ of $\mathrm{Gal}(F/K)$, with the associated function on prime ideals of $K$ equal to $0$, $-1$, $1$ at the
  primes that ramify, are inert and split in $F$; here $K = \mathbb{Q}$.
- D. Zagier, *Elliptic modular forms and their applications*, in *The 1-2-3 of Modular Forms*,
  Universitext, Springer (2008), 1–103,
  <https://people.mpim-bonn.mpg.de/zagier/files/doi/10.1007/978-3-540-74119-0_1/fulltext.pdf>, §6.3, p. 84:
  the multiplicative decomposition $\zeta_K(s) = \zeta(s) L(s, \chi_D)$, for an imaginary quadratic field $K$ (the setting of the
  theorem it comes with, "Let $K$ be an imaginary quadratic field of discriminant $D$").
