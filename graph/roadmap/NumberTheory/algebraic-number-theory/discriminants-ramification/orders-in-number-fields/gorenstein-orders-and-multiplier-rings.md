# Gorenstein orders in number fields and ideals with a given multiplier ring

Let $K$ be a number field and let $O$ be an order in $K$, that is, a subring of the ring of integers of $K$ whose field of fractions is $K$. A fractional ideal of $O$ is here a nonzero finitely generated $O$-submodule $I$ of $K$. It is invertible if $IJ = O$ for some fractional ideal $J$ of $O$. Its multiplier ring is $\{x \in K : xI \subseteq I\}$, which contains $O$. Let

$$
O^\vee = \{ x \in K : \operatorname{Tr}_{K/\mathbb{Q}}(xy) \in \mathbb{Z} \text{ for all } y \in O \}
$$

be the trace dual of $O$, which is a fractional ideal of $O$. The following are equivalent:

1. $O$ is a Gorenstein ring, that is, the localization of $O$ at every prime ideal has finite injective dimension as a module over itself.
2. The fractional ideal $O^\vee$ is invertible.
3. Every fractional ideal of $O$ whose multiplier ring is equal to $O$ is invertible.

## Expansion

Suppose that $O$ is Gorenstein, let $\mathfrak{p}$ be a maximal ideal and put $R = O_\mathfrak{p}$. Then $\operatorname{Ext}^1_R(R/\mathfrak{p}R, R)$ has length one, and a comparison of lengths gives $(R : (R : J)) = J$ for every nonzero finitely generated $R$-submodule $J$ of $K$, where $(A : B) = \{x \in K : xB \subseteq A\}$. If the multiplier ring of $J$ is $R$, then $(R : J(R : J)) = ((R : (R : J)) : J) = (J : J) = R$, and so $J(R : J) = (R : R) = R$. Applied to the localizations of a fractional ideal with multiplier ring $O$, this proves the third statement. The multiplier ring of $O^\vee$ is $O$, because the trace dual of $O^\vee$ is $O$; so the third statement implies the second. Finally, $O^\vee$ is isomorphic to $\operatorname{Hom}_{\mathbb{Z}}(O, \mathbb{Z})$, which has injective dimension at most one over $O$, because $\mathbb{Z}$ has injective dimension one over itself. If $O^\vee$ is invertible, its localization at each prime ideal is isomorphic to the localization of $O$, so $O$ is Gorenstein. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the article of Bass for the characterisation of one-dimensional Gorenstein domains by the ideals with a given multiplier ring, and in the article of Jensen and Thorup for orders in number fields; compare the statement with them and give the places.

## Depends on

- [The ring of integers is an order](is-order-integral-closure.md), for the definition of an order
- [Gorenstein local ring](../../../../RingTheory/local-rings/depth-and-regular-sequences/gorenstein-local-ring.md), also for Gorenstein rings that are not local
- [Injective dimension of an object](../../../../RingTheory/syzygies-and-resolutions/projective-and-global-dimension/injective-dimension.md)

## Proof depends on

- [An order is a Noetherian ring](is-noetherian-ring.md)
- [An order has dimension at most one](dimension-leone.md)
- [An order is a free abelian group](module-free.md)
- [Invertibility of a fractional ideal is local at the maximal ideals](../../../../RingTheory/dedekind-domains/invertible-fractional-ideals/is-unit-iff-is-unit-localize-at-prime.md)
- [Invertible fractional ideals are the locally principal ones](../../../../RingTheory/dedekind-domains/invertible-fractional-ideals/is-unit-iff-is-locally-principal.md)
- [Double dual of a reflexive lattice](../../../../LinearAlgebra/bilinear-and-quadratic-forms/dual-lattices/dual-submodule-flip-dual-submodule-of-is.md), for the trace form
- [A Gorenstein local ring is Cohen–Macaulay](../../../../RingTheory/local-rings/depth-and-regular-sequences/gorenstein-cohen-macaulay.md)

## Sources

- H. Bass, "On the ubiquity of Gorenstein rings", *Mathematische Zeitschrift* 82 (1963), 8–28 (not read; unverified).
- C. U. Jensen and A. Thorup, "Gorenstein orders", *Journal of Pure and Applied Algebra* 219 (2015), 551–562 (not read; unverified).
