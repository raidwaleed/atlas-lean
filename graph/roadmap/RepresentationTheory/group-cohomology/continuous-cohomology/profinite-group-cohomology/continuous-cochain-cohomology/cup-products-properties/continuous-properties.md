# Properties of the cup product on continuous cohomology

Let $G$ be profinite and let $P:A\times B\to C$ be a continuous biadditive equivariant pairing of Hausdorff
abelian topological groups with continuous $G$-actions by automorphisms. This node concerns which laws of the
discrete product extend to the [pairing on continuous cohomology](continuous-cohomology.md) for such $P$.

## Remarks

The source's claims beyond the statement above. Nekovář gives two cup-product identities for a particular class of coefficients. Let $R$ be a complete Noetherian local ring with maximal ideal $\mathfrak m$, and let $G$ be a Hausdorff topological group. Take ind-admissible $R[G]$-modules: each is the union of its $G$-stable finitely generated $R$-submodules on which the action of $G$ is continuous for the $\mathfrak m$-adic topology. Its continuous cochain complex is the direct limit of the continuous cochain complexes of these submodules.

1. For coefficients $A$ and $B$ the cup product takes values in cochains with coefficients in $A\otimes_R B$. It is associative under the canonical identification of the two parenthesisations of a triple tensor product (§3.4.5.1, pp. 84–85).
2. Nekovář also gives a signed interchange identity for the cup product of cochains of degrees $p$ and $q$. It exchanges the coefficient factors and reverses the order of the inputs with sign $(-1)^{pq}$, using a cochain involution homotopic to the identity (§§3.4.5.3–5, pp. 85–87).

## Expansion

A source for the product and its differential rule does not settle the full set of laws for topological
coefficients. Find precise hypotheses and independent references for each of the following comparisons and
state them separately:

- [Naturality](naturality.md) for maps between compatible continuous pairings, and
  [associativity and interchange](associativity-and-skew-commutativity.md) for suitable systems of pairings.
- [Compatibility with connecting maps](connecting-homomorphisms.md) and the
  [two-sequence identity](two-exact-sequences.md), specifying when the short exact sequences give
  [long exact sequences on continuous cohomology](../long-exact-sequence-for-continuous-cohomology.md).

## Depends on

- [Cup product on continuous cohomology](continuous-cohomology.md)
- [The long exact sequence of continuous cohomology](../long-exact-sequence-for-continuous-cohomology.md)

## Proof depends on

- [Cup product of cochains with topological coefficients](continuous-cochains.md)
- [Coboundary rule for a continuous pairing](continuous-coboundary.md)

## Sources

- M. F. Lim, *Poitou-Tate duality over extensions of global fields*, J. Number Theory 132 (2012), 2636–2672,
  <https://arxiv.org/abs/1104.1484v3>:
  Definition 3.3.1, pp. 19–20, for the continuous pairing; Lemma 3.3.2, pp. 20–21, for a compatibility with
  coefficient maps under additional module hypotheses.
- Jan Nekovář, *Selmer complexes*, Astérisque 310, Société Mathématique de France, 2006, §2.1 (p. 51),
  §3.2 (pp. 75–76), §§3.3.1–4 (p. 79), §3.4.1.1 (p. 82), §3.4.5.1 (pp. 84–85) and §§3.4.5.3–5 (pp. 85–87).
- J. S. Milne, *Class Field Theory*, version 4.03 (2020), <https://www.jmilne.org/math/CourseNotes/CFT.pdf>: Chapter II,
  Propositions 1.38–1.39, pp. 73–74, for the ordinary group laws to compare.
- J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., electronic edition, version 2.3:
  Chapter II, §7, the cup product of continuous cochains, pp. 137–138.
