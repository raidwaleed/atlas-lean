# The Sorgenfrey line and its square

The *Sorgenfrey line* $S$ is the set $\mathbb{R}$ of the real numbers with the topology in which a set $U$ is open if for every $x \in U$ there is a real number $y > x$ with $[x, y) \subseteq U$. A space is called *normal* here if its one-point subsets are closed and any two disjoint closed subsets have disjoint open neighbourhoods.

Then $S$ is normal, but the product $S \times S$, with the product topology, is not normal.

## Expansion

Let $A$ and $B$ be disjoint closed subsets of $S$. For each $a \in A$ choose an interval $[a, a')$ that does not meet $B$, and for each $b \in B$ an interval $[b, b')$ that does not meet $A$. An interval of the first kind does not meet one of the second kind, because otherwise the larger of the two left ends would lie in the other interval. So the unions of these intervals separate $A$ and $B$. In $S \times S$ every subset of $D = \{(x, -x) : x \in \mathbb{R}\}$ is closed. If $S \times S$ were normal, there would be for every $M \subseteq D$ an open set $U_M$ that contains $M$ and whose closure does not meet $D \setminus M$. Since $\mathbb{Q}^2$ is dense and $U_M$ is open, $M = D \cap \overline{U_M} = D \cap \overline{U_M \cap \mathbb{Q}^2}$. So $M \mapsto U_M \cap \mathbb{Q}^2$ would be an injective map from the set of all subsets of $D$ to the set of all subsets of the countable set $\mathbb{Q}^2$. This contradicts Cantor's theorem, because $D$ has the cardinality of the set of all subsets of $\mathbb{Q}^2$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the article of Sorgenfrey and in the book of Steen and Seebach for this space and its product with itself, compare the statement and the convention for normal spaces with them and give the places.

## Depends on

- [Topological space](../../../topological-spaces/topological-space.md)
- [Normal space: points are closed and disjoint closed sets have disjoint open neighbourhoods](../../normal-space.md)
- [Product topology](../../../topological-spaces/subspace-quotient-and-dependent-product-topologi/product-topology.md)

## Proof depends on

- [Cantor's theorem: no surjection from a set onto its power set](../../../../SetTheory/sets-functions-relations/functions-composition-and-inverses/cantor-power-set.md)
- [The cardinality of the real line](../../../../SetTheory/cardinal-arithmetic/cardinalities-of-real-intervals/real-line.md)
- [Dense subset of a topological space](../../../topological-spaces/open-and-closed-sets/dense-subset.md)

## Sources

- R. H. Sorgenfrey, *On the topological product of paracompact spaces*, Bulletin of the American Mathematical Society 53 (1947), 631–632 (not read; unverified).
- L. A. Steen and J. A. Seebach, *Counterexamples in Topology*, second edition, Springer-Verlag, 1978 (not read; unverified).
