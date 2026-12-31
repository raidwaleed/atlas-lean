# Maps with the homotopy extension property and embeddings

Let $i : A \to X$ be a continuous map of topological spaces, not assumed to be injective, and let $I = [0, 1]$. Suppose that $i$ has the homotopy extension property with respect to all spaces: for every space $Y$, every continuous map $f : X \to Y$ and every continuous map $g : A \times I \to Y$ with $g(a, 0) = f(i(a))$ for all $a \in A$, there is a continuous map $H : X \times I \to Y$ with $H(x, 0) = f(x)$ for all $x \in X$ and $H(i(a), t) = g(a, t)$ for all $a \in A$ and $t \in I$.

Then $i$ is an embedding: it is injective, and it is a homeomorphism from $A$ onto the subspace $i(A)$ of $X$.

## Expansion

Take for $Y$ the mapping cylinder of $i$, the quotient of the disjoint union of $A \times I$ and $X$ by the relations $(a, 1) \sim i(a)$. Let $f$ be the canonical map of $X$ to $Y$, and let $g(a, t)$ be the class of $(a, 1 - t)$. The homotopy extension property gives a homotopy $H$, and the map $H(\cdot, 1) \circ i$ sends $a$ to the class of $(a, 0)$. This is an embedding of $A$ in the mapping cylinder, because the relations do not touch the points $(a, t)$ with $t < 1$, and these points form an open subset. If a composite of two continuous maps is an embedding, then the map that is applied first is an embedding. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the article of Strøm and in the book of tom Dieck for the result that every cofibration is an embedding, compare the statement with it and give the places.

## Depends on

- [Cofibrations and homotopy extension](../../cofibration.md), for the property of an inclusion
- [Continuous map between topological spaces](../../../../topological-spaces/continuous-map.md)
- [Homeomorphism](../../../../topological-spaces/homeomorphism.md)
- [Subspace topology](../../../../topological-spaces/lattice-of-topologies-and-induced-topologies/subspace-topology.md)
- [Product topology](../../../../topological-spaces/subspace-quotient-and-dependent-product-topologi/product-topology.md)

## Proof depends on

- [Mapping cylinder](../../mapping-cylinders/mapping-cylinder.md)
- [Restricting a quotient map to an open or closed saturated set](../../../../topological-spaces/inducing-maps-embeddings-and-quotient-maps/image-factorization-of-saturated.md)

## Sources

- A. Strøm, *Note on cofibrations*, Mathematica Scandinavica 19 (1966), 11–14 (not read; unverified).
- T. tom Dieck, *Algebraic Topology*, EMS Textbooks in Mathematics, European Mathematical Society, 2008 (not read; unverified).
