# The ∀∃∀-theory of finite distributive lattices is hereditarily undecidable

The set of $\Pi_3$ sentences, of the form $\forall\exists\forall$, true in all finite distributive lattices is hereditarily undecidable, and so is the set of $\Sigma_3$ sentences true in them.

**Theorem (Nies).** Let F-DistrLattices be the class of finite distributive lattices, viewed as structures in the language of partial orders. Then, in the sense of [hereditarily undecidable theories](interpretability-and-hereditary-undecidability.md):

1. $\Sigma_3\text{-}\mathrm{Th}(\text{F-DistrLattices})$ is hereditarily undecidable (Corollary 4.4);
2. $\Pi_3\text{-}\mathrm{Th}(\text{F-DistrLattices})$ is hereditarily undecidable (Theorem 4.8).

In particular both fragments are undecidable. According to the source, $\Pi_2\text{-}\mathrm{Th}$ of finite distributive lattices in the lattice language is decidable, and whether $\Sigma_2\text{-}\mathrm{Th}(\text{F-DistrLattices})$ is undecidable is left open.

## Depends on

- [Hereditarily undecidable theories of classes of structures](interpretability-and-hereditary-undecidability.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The ∃∀-theory of finite nice bipartite graphs is hereditarily undecidable](sigma-2-theory-of-restricted-finite-bipartite.md)
- [The ∃∀-theory of finite bipartite graphs is hereditarily undecidable](sigma-2-theory-of-finite-bipartite-graphs-is.md)
- [Σₖ-schemes and Σₖ-elementary definability](theory-of-all-finite-graphs/sigma-k-elementary-definability.md)
- [Transfer of hereditary undecidability along Σₖ-elementary definability](theory-of-all-finite-graphs/nies-transfer-lemma.md)
- [The ∃∀-theory of finite structures in a finite relational language is hereditarily undecidable](theory-of-all-finite-graphs/sigma-2-theory-of-finite-relational-structures.md)
- [Finite relational structures are Σ₁-elementarily definable in finite simple graphs](theory-of-all-finite-graphs/finite-relational-structures-definable-in-finite-graphs.md)
- [Partially ordered set](../../../../Order/ordered-sets/preorders-partial-orders-and-bounds/partial-order.md)

## Expansion

Clause 1 combines a $\Sigma_2$ definition of finite partial orders in finite distributive lattices (Proposition 4.1) with Schmerl's hereditary undecidability of $\Sigma_2\text{-}\mathrm{Th}$ of finite lattices and partial orders (Theorem 4.3), through the Transfer Lemma. Clause 2 defines the class of finite bipartite graphs with at least three vertices on each side, every vertex of degree at least two and complement without isolated vertices in finite distributive lattices by a $\Sigma_1$ scheme with parameters, and transfers the hereditary undecidability of its $\Sigma_2$ theory (Corollary 4.7).

In the steps, structures are nonempty and their signatures are finite and have relation symbols only.

- Define, for classes $\mathcal C$ and $\mathcal D$ of structures, the signature of $\mathcal C$ containing equality, that $\mathcal C$ is [$\Sigma_k$-elementarily definable with parameters](theory-of-all-finite-graphs/sigma-k-elementary-definability.md) in $\mathcal D$: there are $\Sigma_k$ formulas with parameter variables $\bar p$, one defining a set $U$ of representatives and, for each relation symbol of $\mathcal C$ including equality, one defining the relation and one defining its complement, such that every member of $\mathcal C$ is isomorphic to the quotient $U/{\sim}$ obtained in some member of $\mathcal D$ at some parameters for which $U$ is nonempty, each pair of formulas defines complementary relations on $U$ and the formula for equality defines a congruence $\sim$ on $U$. A relation holds in $U/{\sim}$ when its formula holds of representatives; two different elements of $U$ may represent the same element of the quotient (Nies, 1996, Section 3).
- Define $\mathcal C$ to be $\Sigma_k$-elementarily definable in $\mathcal D$ when this holds with formulas that use no parameters (Nies, 1996, Section 3).
- Prove that if $\mathcal C$ is $\Sigma_k$-elementarily definable in $\mathcal D$, the language of $\mathcal C$ contains equality, $r \ge 2$, $k \ge 1$ and $\Sigma_r\text{-}\mathrm{Th}(\mathcal C)$ is [hereditarily undecidable](interpretability-and-hereditary-undecidability.md), then $\Sigma_{r+k-1}\text{-}\mathrm{Th}(\mathcal D)$ is hereditarily undecidable (Nies, 1996, Transfer Lemma 3.1(i); clause 1 of the [transfer page](theory-of-all-finite-graphs/nies-transfer-lemma.md)).
- Prove that if $\mathcal C$ is $\Sigma_k$-elementarily definable with parameters in $\mathcal D$, the language of $\mathcal C$ contains equality, $r \ge 2$, $k \ge 1$ and $\Pi_{r+1}\text{-}\mathrm{Th}(\mathcal C)$ is hereditarily undecidable, then $\Pi_{r+k}\text{-}\mathrm{Th}(\mathcal D)$ is hereditarily undecidable (Nies, 1996, Transfer Lemma 3.1(ii); clause 2 of the [transfer page](theory-of-all-finite-graphs/nies-transfer-lemma.md)).
- Define the same notions for a signature of $\mathcal C$ without equality. Call two elements of a structure $A$ indistinguishable if exchanging one for the other in any single argument of any relation of $A$, with the other arguments fixed, never changes whether the relation holds. This is a congruence; let $A^{\mathrm{red}}$ be the quotient of $A$ by it. Leave out the two formulas for equality, let $U$ carry the relations that the other formulas define, and ask that $A^{\mathrm{red}} \cong U^{\mathrm{red}}$ instead of $A \cong U/{\sim}$ (Nies, 1996, Section 3, before Transfer Lemma 3.2).
- Prove that $A$ and $A^{\mathrm{red}}$ satisfy the same sentences without equality, and that both transfer statements therefore hold, with this definability, when the signature of $\mathcal C$ has no equality (Nies, 1996, Transfer Lemma without Equality 3.2).
- Prove that every finite [partial order](../../../../Order/ordered-sets/preorders-partial-orders-and-bounds/partial-order.md) is isomorphic to the set of nonzero join-irreducible elements of some finite distributive lattice with least element $0$, ordered by the lattice order (used without proof in Nies, 1996, proof of Proposition 4.1, citing Grätzer, *General lattice theory*, 1978).
- Prove that in finite lattices the nonzero join-irreducible elements are defined by a single $\Sigma_2$ formula in the language of [partial orders](../../../../Order/ordered-sets/preorders-partial-orders-and-bounds/partial-order.md) (Nies, 1996, proof of Proposition 4.1).
- Prove that the class of finite partial orders is $\Sigma_2$-elementarily definable in F-DistrLattices (Nies, 1996, Proposition 4.1).
- Prove that the class of finite undirected graphs with at least three vertices, in the signature that has only the edge relation and no equality, is $\Sigma_1$-elementarily definable in the class of finite lattices viewed as partial orders, and therefore in the larger class of finite partial orders (used without proof in Nies, 1996, proof of Theorem 4.3, citing Lerman, Appendix A).
- Prove that for every finite relational language $L$ the class of finite $L$-structures is $\Sigma_1$-elementarily definable in that class of graphs (Nies, 1996, proofs of Theorems 4.2 and 4.3). If $L$ has equality and all its symbols have positive arity, the coding graphs of [the statement for all finite graphs](theory-of-all-finite-graphs/finite-relational-structures-definable-in-finite-graphs.md) show this; they contain cycles, so they have at least three vertices. Replace a symbol $P$ of arity $0$ by a unary symbol that holds of every element if $P$ is true and of none if $P$ is false. Then $P$ is defined by saying that some element of $U$ satisfies the formula for the unary symbol, and $\neg P$ by saying that some element of $U$ satisfies the formula for its complement. Both statements are $\Sigma_1$, and they are correct because $U$ is nonempty. If $L$ has no equality, add it for the construction and leave out its two formulas afterwards. The map from $U$ onto the coded structure $A$ preserves every relation and its complement, so $A^{\mathrm{red}} \cong U^{\mathrm{red}}$.
- Prove that the class of finite undirected graphs with at least three vertices is also $\Sigma_1$-elementarily definable in the class of finite lattices viewed as partial orders when its signature has the edge relation and equality (derived here from the two steps above).
- Prove that $\Sigma_2\text{-}\mathrm{Th}$ of the class of finite lattices viewed as partial orders and $\Sigma_2\text{-}\mathrm{Th}$ of the class of finite partial orders are each hereditarily undecidable (Schmerl; Nies, 1996, Theorem 4.3). Start from a language $L$ for which [$\Sigma_2\text{-}\mathrm{Th}$ of the finite $L$-structures](theory-of-all-finite-graphs/sigma-2-theory-of-finite-relational-structures.md) is hereditarily undecidable; go to graphs by the transfer statement with equality and from graphs to lattices and to partial orders by the one without equality, both times with $r = 2$ and $k = 1$. The result for partial orders does not give the one for the smaller class of lattices.
- Define F-BiGraphs* as the class of finite bipartite graphs with at least three vertices on each side in which every vertex is joined to at least two vertices and no vertex is joined to every vertex of the other side (Nies, 1996, Section 4).
- Prove that $\Pi_3\text{-}\mathrm{Th}(\text{F-BiGraphs*})$ is hereditarily undecidable (stated without proof in Nies, 1996, proof of Theorem 4.8).
- Prove that F-BiGraphs* is $\Sigma_1$-elementarily definable with parameters in F-DistrLattices (Nies, 1996, proof of Theorem 4.8).

## Sources

- A. Nies, "Undecidable fragments of elementary theories", *Algebra Universalis* 35(1):8–33, 1996, doi:10.1007/BF01190967; read in the author's open-access copy at <https://www.cs.auckland.ac.nz/~nies/papers/Fragments.pdf>: Section 1, the conventions before Section 2, Section 3 (the Transfer Lemma), Proposition 4.1, Theorem 4.3, Corollaries 4.4 and 4.7, Theorem 4.8 and Table 2.
