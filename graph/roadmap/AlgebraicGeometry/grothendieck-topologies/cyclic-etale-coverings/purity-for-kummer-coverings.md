# Purity for Kummer coverings of a nonsingular variety

Let $k$ be a separably closed field, $V$ a complete connected nonsingular variety over $k$, with
function field $K = k(V)$, let $n \ge 1$ be an integer not divisible by the characteristic of $k$,
and let $g \in K^\times$. The $K$-algebra $L = K[T]/(T^n - g)$ is finite étale, since $T^n - g$ is
separable. Let $V'$ be the normalization of $V$ in $L$, a finite $V$-scheme. Then $V' \to V$ is
étale if and only if $n$ divides $\operatorname{ord}_Z(g)$ for every prime divisor $Z$ of $V$.

Milne's Lemma III.9.2 is stated for a complete nonsingular variety, and from just before his
Proposition III.9.1 on, his field $k$ is separably closed. As $k$ is separably closed, $K$ contains
$n$ distinct $n$-th roots of 1, and if $d$ is the order of the class of $g$ in
$K^\times / K^{\times n}$, then $L$ is a product of $n/d$ copies of the field $K(g^{1/n})$, which has
degree $d$ over $K$ by Kummer theory. So $V'$ is a disjoint union of copies of the normalization of
$V$ in $K(g^{1/n})$, the covering of Milne's proof, and it is étale over $V$ exactly when that
normalization is.

This is the key step of Milne's proof of his Lemma III.9.2: for the "if", the discrete valuation
ring $\mathcal{O}_{V, Z}$ at the generic point of every prime divisor $Z$ is unramified in $L$, and the
purity theorem of Zariski and Nagata, which Milne cites from SGA 1, X 3.1, extends étaleness from
codimension one; for the "only if", an $n$-th root of $g$ in an unramified extension of
$\mathcal{O}_{V, Z}$ has valuation $\operatorname{ord}_Z(g)/n$.

## Proof sketch

One argument goes as follows:

- the computation at a prime divisor $Z$ with $\operatorname{ord}_Z(g) = n m$: for a uniformizer
  $\pi$ of $\mathcal{O}_{V, Z}$, $g \pi^{-nm}$ is a unit $u$ and $T \mapsto \pi^m T$ identifies $L$ with
  $K[T]/(T^n - u)$, whose integral model $\mathcal{O}_{V,Z}[T]/(T^n-u)$ is normal and finite étale over $\mathcal{O}_{V, Z}$ because $n$ and $u$ are units there; a
  related result over an open set is
  [Local universal property of a normalized Kummer cover](../../schemes-and-morphisms/immersions-proper-and-quasi-finite-morphisms/exists-unique-lift-from-normalization-ku.md):
  on an affine open where $n$ is invertible and $g h^{-n}$ is a unit $u$, for some
  $h \in K^\times$, a morphism into that open with an $n$-th root of $u$ lifts uniquely to the
  normalization of $V$ in $L$, with $h^{-1} T$ pulling back to that root;
- the purity theorem: for a quasi-finite dominant morphism $f \colon X \to Y$ of integral schemes,
  with $X$ normal and $Y$ regular and locally noetherian, the set of points of $X$ where $f$ is not
  étale, if it is not all of $X$, has codimension one in $X$ at each of its points (SGA 1, X,
  Théorème 3.1, which is recalled there without proof), applied to the connected components of
  $V'$, which are étale over $V$ at their generic points as $L$ is separable over $K$;

## Depends on

- [Geometrically reduced variety over a field](../../schemes-and-morphisms/schemes-and-varieties-over-a-field/varieties-over-a-field/is-variety.md),
  for varieties over a field
- [Étale morphisms of schemes](../../schemes-and-morphisms/etale-smooth-and-unramified-morphisms/etale-morphism-of-schemes.md)

## Proof depends on

- [A regular local ring is a unique factorization domain](../../../RingTheory/local-rings/regular-local-rings/regular-local-ufd.md), to write $g$ locally as a unit times an $n$-th power
- [Adjoining an n-th root of a unit is finite étale when n is invertible](../../../RingTheory/algebras-and-differentials/etale-unramified-and-quasi-finite-algebras/etale-and-finite-x-pow-sub-c-of-is-unit.md)
- [Étale algebras over regular rings are regular](../../../RingTheory/local-rings/regular-local-rings/smooth-algebras-over-regular-rings-are-regular/of-etale.md), for the normality of this algebra
- [Localization at a height-one prime is a DVR](../../../RingTheory/valuation-rings/discrete-valuation-rings-at-height-one-primes/is-discrete-valuation-ring-of-height-eq.md), for the local rings at the prime divisors
- [Étaleness of a flat algebra at a prime](../../../RingTheory/algebras-and-differentials/the-tale-locus/is-etale-at-iff-map-eq-of-flat.md), for the ramification index $1$ in the converse
- [Additive valuations scale by the ramification index](../../../RingTheory/ramification/ramification-index-and-inertia-degree/add-val-algebra-map-eq-ramification-idx.md)

## Related topics

- [A Kummer extension is unramified at a prime divisor where the valuation is divisible by n](kummer-extension-unramified-at-prime-divisors.md), the step of Milne's proof at one prime divisor
- [Purity of ramification locus](../etale-site-and-fundamental-group/etale-fundamental-group/purity-of-ramification-locus.md), the pointwise form of the purity theorem
- [Local universal property of a normalized Kummer cover](../../schemes-and-morphisms/immersions-proper-and-quasi-finite-morphisms/exists-unique-lift-from-normalization-ku.md)

## Sources

- J. S. Milne, *Abelian Varieties*, course notes, version 2.00 (2008),
  <https://www.jmilne.org/math/CourseNotes/AV.pdf>: Chapter III, §9, p. 113 ("Henceforth, $k$ will
  be separably closed", just before Proposition 9.1), and Lemma 9.2, for a complete nonsingular
  variety, and its proof, p. 114.
- A. Grothendieck, *Revêtements étales et groupe fondamental* (SGA 1), Lecture Notes in
  Mathematics 224, Springer, 1971; read in the annotated edition of the Société Mathématique de
  France (Documents Mathématiques 3, 2003), arXiv:math/0206203v2, whose page numbers are given:
  Exposé X, Théorème de pureté 3.1 (Zariski–Nagata) and Corollaire 3.2, p. 212.
