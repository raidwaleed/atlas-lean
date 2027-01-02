# Semistability descends to a regular birational target

Let $T$ be the spectrum of the ring of integers of a number field and $f:Z\to M$ a proper birational morphism between integral regular proper flat $T$-surfaces inducing an isomorphism on their smooth generic curves. Suppose the geometric fibres of $Z$ are reduced with at worst nodes. Then $f$ is an isomorphism over a neighbourhood of every point where $M\to T$ is not smooth. Consequently the geometric fibres of $M$ are reduced with at worst nodes.

## Depends on

- [Ring of integers of a number field](../../../../NumberTheory/algebraic-number-theory/number-fields-embeddings/ring-of-integers.md)
- [Flat morphism of schemes](../../../schemes-and-morphisms/flat-morphisms-and-descent/flat-morphism-of-schemes.md)
- [Birational morphism](../../../not-yet-classified/birational-resolution/is-birational-morphism.md)
- [Nodal curves](../../stable-curves-and-their-moduli/marked-curve-stabilization/is-nodal.md), applied to geometric fibres.
- [Discrete valuation rings](../../../../RingTheory/local-rings/adic-and-derived-completion/adic-completion/discrete-valuation-ring.md), for the base uniformizer.
- [Regular local ring](../../../../RingTheory/local-rings/regular-local-rings/regular-local-ring.md)

## Proof depends on

- [Quotient of a regular local ring by a regular parameter is regular](../../../../RingTheory/local-rings/regular-local-rings/quotient-span-singleton-of-not-mem-sq-of.md), when $\pi\notin\mathfrak m_x^2$. The other hypothesis holds because $\pi$ is nonzero in the local domain, hence outside its unique minimal prime.
- [Finite-type normal domains of dimension at most one over a perfect field are smooth](../../../../RingTheory/algebras-and-differentials/smooth-and-formally-smooth-algebras/of-is-integrally-closed-of-krull-dim-le.md), on a normal integral affine neighbourhood of a regular closed point of the fibre over the finite residue field. Such a neighbourhood exists since the regular locus of a finite type scheme over a field is open and one can remove the other components.
- [Smoothness at a point from flatness and the fibre](../../../schemes-and-morphisms/etale-smooth-and-unramified-morphisms/smooth-morphisms/mem-smooth-locus-of-mem-smooth-locus-fib.md), applied on affine charts of the flat finitely presented model.
- The nonsmooth locus of the structure morphism is closed, so it suffices to cover its closed points by isomorphism neighbourhoods.
- [The ring of integers of a number field is a Dedekind domain](../../../../NumberTheory/algebraic-number-theory/number-fields-embeddings/ring-of-integers-dedekind.md)
- [Regular local rings of dimension at most two are UFDs](../../../../RingTheory/local-rings/regular-local-rings/unique-factorization-monoid-of-ring-krul.md), hence integrally closed by clearing a reduced denominator in a monic equation.
- [Localization at a height-one prime is a DVR](../../../../RingTheory/valuation-rings/discrete-valuation-rings-at-height-one-primes/is-discrete-valuation-ring-of-height-eq.md), at the generic point of a fibre component.
- [Finite morphisms are the proper locally quasi-finite morphisms](../../../schemes-and-morphisms/immersions-proper-and-quasi-finite-morphisms/zariski-s-main-theorem/finite-iff-proper-and-locally-quasi-finite.md). For a proper map, fibre dimension is upper semicontinuous.
- [An integral morphism of integral schemes inducing a generic isomorphism onto a normal target is an isomorphism](../../../schemes-and-morphisms/immersions-proper-and-quasi-finite-morphisms/integral-morphisms-onto-normal-schemes/is-iso-of-is-integral-hom-of-is-iso-stal.md).

## Expansion

Check the direction of the domination criterion against the source. At a closed point $x$ of a nonsmooth fibre where smoothness fails, the local base uniformizer belongs to $\mathfrak m_x^2$: otherwise its quotient in the regular local ring would be regular and the residue field of the base is perfect. Any component above $x$ would give order at least two for that uniformizer. Use reducedness to rule this out, then pass from finiteness near $x$ to an isomorphism.

## Sources

- Q. Liu, *Stable reduction of finite covers of curves*, for the semistable domination problem.
