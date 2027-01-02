# Long exact sequence of a triple: for subspaces $B \subseteq A \subseteq X$, $\cdots \to H_n(A, B) \to H_n(X, B) \to H_n(X, A) \to H_{n-1}(A, B) \to \cdots$ is exact in singular homology

Let $X$ be a topological space and $B \subseteq A \subseteq X$ subspaces. In integral [relative singular homology](relative-homology.md), the sequence

$$\cdots \to H_n(A, B) \to H_n(X, B) \to H_n(X, A) \xrightarrow{\ \delta\ } H_{n-1}(A, B) \to H_{n-1}(X, B) \to \cdots$$

is [exact](../../../../Algebra/modules/exact-sequence-groups.md). Here $n$ runs through all integers, and the groups in negative degrees are $0$. The first two maps are [induced](relative-homology-induced-homomorphism.md) by the inclusions of pairs $(A, B) \to (X, B)$ and $(X, B) \to (X, A)$, and $\delta$ is the connecting homomorphism of the short exact sequence $0 \to C(A,B) \to C(X,B) \to C(X,A) \to 0$ of relative singular chain complexes.

See [Long exact sequence of a pair in singular homology](homology-long-exact-sequence-pair.md).

## Proof sketch

The inclusions $C_*(B) \subseteq C_*(A) \subseteq C_*(X)$ give a [short exact sequence of chain complexes](../../../../Algebra/modules/short-exact-sequence-chain-complexes.md) $0 \to C_*(A)/C_*(B) \to C_*(X)/C_*(B) \to C_*(X)/C_*(A) \to 0$, by the [third isomorphism theorem for groups](../../../../GroupTheory/group-basics/homomorphisms-and-isomorphism-theorems/third-isomorphism-theorem.md). The [long exact sequence in homology](../../../../CategoryTheory/homological-algebra/complexes-and-homology/homology-sequences-and-functoriality/long-exact-homology-sequence.md) of a short exact sequence of chain complexes gives the exact sequence. By the zig-zag recipe, its connecting homomorphism $\delta$ sends the class of a relative cycle represented by $x \in C_n(X)$, with $\partial x \in C_{n-1}(A)$, to the class of $\partial x$ modulo $C_{n-1}(B)$.

## Sources

- Allen Hatcher, Algebraic Topology, Cambridge University Press, 2002.
