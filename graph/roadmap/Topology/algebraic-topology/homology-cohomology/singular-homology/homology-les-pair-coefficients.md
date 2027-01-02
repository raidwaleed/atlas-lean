# Long exact sequence of a pair in homology with coefficients in an abelian group G: ⋯ → H_n(A; G) → H_n(X; G) → H_n(X, A; G) → H_{n−1}(A; G) → ⋯

Let $X$ be a topological space, $A \subseteq X$ a [subspace](../../../topological-spaces/lattice-of-topologies-and-induced-topologies/subspace-topology.md) and $G$ an abelian group. The groups $H_n(A;G)$ and $H_n(X;G)$ are [singular homology](../singular-homology-functor.md) groups with coefficients in $G$, and $H_n(X,A;G)$ is [relative singular homology with coefficients](relative-homology-with-coefficients.md) in $G$. Let $i\colon A \to X$ be the inclusion, and let $j\colon (X,\varnothing) \to (X,A)$ be the identity of $X$ regarded as a map of pairs, with the [induced homomorphisms](relative-homology-induced-homomorphism.md) $i_*$ and $j_*$. For each $n \ge 1$ define $\partial\colon H_n(X,A;G) \to H_{n-1}(A;G)$ as follows. A class in $H_n(X,A;G)$ is represented by a chain $c \in C_n(X;G)$ with $\partial c \in C_{n-1}(A;G)$, and $\partial$ sends that class to the class of $\partial c$. Then the sequence of singular homology groups with coefficients in $G$

$$\cdots \to H_n(A;G) \xrightarrow{i_*} H_n(X;G) \xrightarrow{j_*} H_n(X,A;G) \xrightarrow{\partial} H_{n-1}(A;G) \xrightarrow{i_*} \cdots \to H_0(X,A;G) \to 0$$

is well defined and [exact](../../../../Algebra/modules/exact-sequence-groups.md).

See [Long exact sequence of a pair in singular homology](homology-long-exact-sequence-pair.md).

## Proof sketch

Singular chains with coefficients give a sequence of chain complexes $0 \to C_\bullet(A;G) \to C_\bullet(X;G) \to C_\bullet(X,A;G) \to 0$. The first map is injective because a singular simplex in $A$ is a singular simplex in $X$. The relative complex is the quotient $C_\bullet(X;G)/C_\bullet(A;G)$, so the sequence is short exact. The [long exact sequence in homology](../../../../CategoryTheory/homological-algebra/complexes-and-homology/homology-sequences-and-functoriality/long-exact-homology-sequence.md) of a short exact sequence of chain complexes then gives the exact sequence. Its connecting homomorphism is the map $\partial$ described in the statement.

## Sources

- Allen Hatcher, Algebraic Topology, Cambridge University Press, 2002.
