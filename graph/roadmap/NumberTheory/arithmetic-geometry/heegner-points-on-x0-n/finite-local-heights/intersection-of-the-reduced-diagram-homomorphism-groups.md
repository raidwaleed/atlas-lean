# Intersection of the reduced diagram homomorphism groups

Let $W$ be a complete discrete valuation ring with uniformizer $\pi$ and algebraically
closed residue field $k$. Write $W_n=W/(\pi^n)$ for $n\ge1$. Let $X=(\phi:E\to E')$
and $Y=(\psi:F\to F')$ be cyclic isogeny diagrams of elliptic curves over $W$,
with all four curves abelian schemes of relative dimension one. Write $X_n,Y_n$
for their reductions over $W_n$ and put $H_n=\operatorname{Hom}_{W_n}(Y_n,X_n)$.

Inside $H_1$, the reductions of homomorphisms over $W$ are precisely those
admitting a lift at every finite level:

$$
\operatorname{im}\bigl(\operatorname{Hom}_W(Y,X)\to H_1\bigr)
=\bigcap_{n\ge1}\operatorname{im}(H_n\to H_1).
$$

The lifts on the right are not assumed to be compatible.

## Depends on

- [Complete discrete valuation rings with a specified uniformizer](../../../../RingTheory/local-rings/adic-and-derived-completion/adic-completion/complete-discrete-valuation-ring.md)
- [Quotient ring of a commutative ring by an ideal](../../../../RingTheory/commutative-rings/ideals-and-ideal-operations/quotient-ring.md), for $W_n$.
- [Abelian scheme](../../../../AlgebraicGeometry/abelian-varieties/abelian-schemes/abelian-scheme.md)
- [Homomorphisms between cyclic isogeny diagrams](homomorphisms-of-cyclic-isogeny-diagrams.md), for the commuting pairs.

## Proof depends on

- [Discrete valuation rings](../../../../RingTheory/local-rings/adic-and-derived-completion/adic-completion/discrete-valuation-ring.md), for the Noetherian local base.
- [Proper morphisms of schemes](../../../../AlgebraicGeometry/schemes-and-morphisms/immersions-proper-and-quasi-finite-morphisms/proper-scheme-morphisms.md), in particular separatedness of the targets.
- [Reduction injectivity for homomorphisms of isogeny diagrams](reduction-injectivity-for-homomorphisms-of-isogeny-diagrams.md), for compatibility of the lifts.
- [Grothendieck's existence theorem](../../../../AlgebraicGeometry/abelian-varieties/deformations-and-p-divisible-groups/grothendieck-existence-theorem.md), item 2 in its compatible-system form, for algebraizing the component maps and detecting equalities of morphisms.
- [Homomorphisms of abelian schemes and commutativity](../../../../AlgebraicGeometry/abelian-varieties/homomorphisms-of-abelian-schemes.md), item 1, for the algebraized maps once they preserve zero.

## Expansion

Check preservation of the two zero sections and commutativity of the isogeny square separately after algebraization.

## Sources

The argument is derived here.
