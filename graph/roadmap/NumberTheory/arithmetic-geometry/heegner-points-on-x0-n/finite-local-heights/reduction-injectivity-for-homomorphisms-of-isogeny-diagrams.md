# Reduction injectivity for homomorphisms of isogeny diagrams

Let $W$ be a complete discrete valuation ring with uniformizer $\pi$ and algebraically
closed residue field $k$. Write $W_n=W/(\pi^n)$ for $n\ge1$. Let $X=(\phi:E\to E')$
and $Y=(\psi:F\to F')$ be cyclic isogeny diagrams of elliptic curves over $W$,
with all four curves abelian schemes of relative dimension one. Write $X_n,Y_n$
for their reductions over $W_n$ and put $H_n=\operatorname{Hom}_{W_n}(Y_n,X_n)$.

For every $n\ge1$ the reduction map

$$
H_n\longrightarrow H_1=\operatorname{Hom}_k(Y_1,X_1)
$$

is injective. There is no restriction on the residue characteristic relative to the degree of the diagrams.

## Depends on

- [Complete discrete valuation rings with a specified uniformizer](../../../../RingTheory/local-rings/adic-and-derived-completion/adic-completion/complete-discrete-valuation-ring.md)
- [Quotient ring of a commutative ring by an ideal](../../../../RingTheory/commutative-rings/ideals-and-ideal-operations/quotient-ring.md), for $W_n$.
- [Abelian scheme](../../../../AlgebraicGeometry/abelian-varieties/abelian-schemes/abelian-scheme.md)
- [Homomorphisms between cyclic isogeny diagrams](homomorphisms-of-cyclic-isogeny-diagrams.md), for the commuting pairs.

## Proof depends on

- [Discrete valuation rings](../../../../RingTheory/local-rings/adic-and-derived-completion/adic-completion/discrete-valuation-ring.md), for the Noetherian local base.
- [Proper morphisms of schemes](../../../../AlgebraicGeometry/schemes-and-morphisms/immersions-proper-and-quasi-finite-morphisms/proper-scheme-morphisms.md), in particular separatedness of the targets.
- [A quotient of a Noetherian ring is Noetherian](../../../../RingTheory/noetherian-and-artinian-rings/noetherian-modules-and-rings-basics/quotient-rings.md)
- [Prime spectrum and residue fields of a ring](../../../../RingTheory/algebras-and-differentials/kahler-differentials-and-derivations/differentials-and-infinitesimal-lifting/prime-spectrum-of-a-ring.md) and [the nilradical as the intersection of the prime ideals](../../../../RingTheory/commutative-rings/ideals-and-ideal-operations/prime-ideals-and-radicals/nilradical-intersection-of-primes.md), for the one-point spectrum of $W_n$.
- [Homomorphisms of abelian schemes and commutativity](../../../../AlgebraicGeometry/abelian-varieties/homomorphisms-of-abelian-schemes.md), item 3, for taking differences of homomorphisms.
- [Smooth morphisms of schemes](../../../../AlgebraicGeometry/schemes-and-morphisms/etale-smooth-and-unramified-morphisms/smooth-morphisms/smooth-morphism-of-schemes.md), [flatness of a smooth algebra](../../../../RingTheory/algebras-and-differentials/smooth-and-formally-smooth-algebras/smooth-algebras-are-flat/flatness-of-the-underlying-module.md) and [flat morphisms of schemes](../../../../AlgebraicGeometry/schemes-and-morphisms/flat-morphisms-and-descent/flat-morphism-of-schemes.md), to check flatness on affine opens.
- [Smooth schemes over a field are reduced](../../../../AlgebraicGeometry/schemes-and-morphisms/etale-smooth-and-unramified-morphisms/smooth-morphisms/is-reduced-of-smooth-over-field.md), applied to the smooth geometric fibres of the elliptic curves.
- [Rigidity lemma](../../../../AlgebraicGeometry/abelian-varieties/rigidity-line-bundles-and-duality/rigidity-lemma.md), over $\operatorname{Spec} W_n$ for each component of a difference.

## Expansion

Distinguish constancy on the closed fibre from factorization over the full thickening.
Use the zero section to identify the resulting constant map.

## Sources

The argument is derived here.
