# The ∃∀-theory of finite nice bipartite graphs is hereditarily undecidable

The set of $\Sigma_2$ sentences, of the form $\exists\forall$, true in all finite bipartite graphs with at least three vertices on each side, every vertex joined to at least two vertices and missing at least one vertex on the other side, is hereditarily undecidable.

**Nice bipartite graphs.** Bipartite graphs are structures $(\mathrm{Le}, \mathrm{Ri}, E)$ in the language with unary predicates $\mathrm{Le}$, $\mathrm{Ri}$ and a binary predicate $E$, satisfying $\forall x\,(\mathrm{Le}\,x \leftrightarrow \neg\mathrm{Ri}\,x)$ and $\forall x\,\forall y\,(E\,xy \to \mathrm{Le}\,x \wedge \mathrm{Ri}\,y)$. F-BiGraphs* (Nies's name; Nation and Paolini call these graphs *nice*, Definition 2.2 of arXiv:2511.13149v1, whose Fact 2.3 cites Nies's Corollary 4.7 as Theorem 4.7) is the class of finite bipartite graphs with $|\mathrm{Le}| \ge 3$ and $|\mathrm{Ri}| \ge 3$ in which every vertex is joined by $E$ to at least two vertices and the complement graph $(\mathrm{Le}, \mathrm{Ri}, \mathrm{Le} \times \mathrm{Ri} \setminus E)$ has no isolated vertices.

**Theorem (Nies).** $\Sigma_2\text{-}\mathrm{Th}(\text{F-BiGraphs*})$ is hereditarily undecidable, in the sense of [hereditarily undecidable theories](interpretability-and-hereditary-undecidability.md) (Corollary 4.7 of the source).

Hereditary undecidability of the $\Sigma_2$ theory of all finite bipartite graphs does not by itself give this: the subclass has more true sentences. The source obtains the corollary from the proof of its Corollary 4.5, whose coding graphs lie in F-BiGraphs*. These graphs are the finite nice bipartite graphs that the reductions for finite distributive lattices and for free lattices start from.

## Depends on

- [Hereditarily undecidable theories of classes of structures](interpretability-and-hereditary-undecidability.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The ∃∀-theory of finite bipartite graphs is hereditarily undecidable](sigma-2-theory-of-finite-bipartite-graphs-is.md)
- [Σₖ-schemes and Σₖ-elementary definability](theory-of-all-finite-graphs/sigma-k-elementary-definability.md)
- [Transfer of hereditary undecidability along Σₖ-elementary definability](theory-of-all-finite-graphs/nies-transfer-lemma.md)

## Expansion

The proof of Corollary 4.5 codes computations in finite structures of a finite relational language (Theorem 2.1), defines these structures in finite graphs by $\Sigma_1$ schemes (Theorem 4.2), and builds the coding graph as a bipartite graph, possible because all cycles used have even length. Every vertex of that graph lies on an induced cycle of length at least $6$ (Nies's formulas $\mathrm{Cyc}_k$ exclude chords), so it has at least two neighbors and at least one non-neighbor on the other side, and the graph lies in F-BiGraphs*. A good expansion links the undecidable problem coded in Theorem 2.1 and the definability of finite structures in finite graphs (Theorem 4.2), and checks that the coding graphs lie in F-BiGraphs*.

- Define, for classes $\mathcal C$ and $\mathcal D$ of nonempty structures in finite relational languages, the language of $\mathcal C$ containing equality, that $\mathcal C$ is [$\Sigma_k$-elementarily definable](theory-of-all-finite-graphs/sigma-k-elementary-definability.md) in $\mathcal D$: there are parameter-free $\Sigma_k$ formulas of the language of $\mathcal D$, the same for all members of $\mathcal C$, defining a universe and, for each relation symbol of $\mathcal C$ including equality, the relation and its complement, such that every $A \in \mathcal C$ has a $D \in \mathcal D$ with the following properties. The universe $S$ defined in $D$ is nonempty. For every $n$-ary relation symbol the two defined relations are complementary on $S^n$. The relation $\sim$ defined for equality is an equivalence relation on $S$, and every defined relation depends only on the $\sim$-classes of its arguments. Finally, $A$ is isomorphic to the quotient by $\sim$ of the structure defined on $S$ (Nies, 1996, Section 3).
- Prove that if $\mathcal C$ is $\Sigma_k$-elementarily definable in $\mathcal D$, the language of $\mathcal C$ contains equality, $r \ge 2$, $k \ge 1$ and $\Sigma_r\text{-}\mathrm{Th}(\mathcal C)$ is [hereditarily undecidable](interpretability-and-hereditary-undecidability.md), then $\Sigma_{r+k-1}\text{-}\mathrm{Th}(\mathcal D)$ is hereditarily undecidable. This is item 1 of the [transfer lemma](theory-of-all-finite-graphs/nies-transfer-lemma.md) (Nies, 1996, Transfer Lemma 3.1(i)).
- Define, for a finite nonempty structure $A$ in a finite relational language, the bipartite coding graph $G_A$: the elements of $A$ and, for each relation symbol and its complement, the tuples in it are left vertices marked by membership in two even cycles of fixed lengths specific to that set, and each tuple vertex is joined to its $i$-th entry by a chain of even length depending on $i$ whose inner vertices carry marker cycles of the relation; all marker cycles are induced and have length at least $6$ (Nies, 1996, proofs of Theorem 4.2 and Corollary 4.5).
- Prove that every vertex of $G_A$ lies on an induced cycle of length at least $6$ (stated without proof in Nies, 1996, Section 4).
- Prove that in a bipartite graph a vertex on an induced cycle of length at least $6$ has at least two neighbors and a non-neighbor on the other side (not covered in Nies, 1996, Section 4).
- Prove that a bipartite graph containing a cycle of length at least $6$ has at least three vertices on each side (not covered in Nies, 1996, Section 4).
- Prove that every $G_A$ lies in F-BiGraphs* (Nies, 1996, Section 4).
- Prove that for every finite relational language $L$ with equality the class of finite nonempty $L$-structures is $\Sigma_1$-elementarily definable in F-BiGraphs* via $A \mapsto G_A$ (Nies, 1996, Section 4).

## Sources

- A. Nies, "Undecidable fragments of elementary theories", *Algebra Universalis* 35(1):8–33, 1996, doi:10.1007/BF01190967; read in the author's open-access copy at <https://www.cs.auckland.ac.nz/~nies/papers/Fragments.pdf>: Theorem 2.1, Theorem 4.2, Corollary 4.5 and its proof, the definition of BiGraphs* and Corollary 4.7 in Section 4.
