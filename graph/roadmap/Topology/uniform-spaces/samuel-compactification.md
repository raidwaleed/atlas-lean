# Samuel compactification of a uniform space

Every compact Hausdorff space is regarded here as a uniform space whose entourages are the neighbourhoods of the diagonal. Let $X$ be a uniform space; no separation axiom is assumed, and $X$ may be empty. There are a compact Hausdorff space $sX$ and a uniformly continuous map $i \colon X \to sX$ with dense image such that for every compact Hausdorff space $K$ and every uniformly continuous map $g \colon X \to K$ there is exactly one continuous map $\hat g \colon sX \to K$ with $\hat g \circ i = g$.

The pair $(sX, i)$ is called the Samuel compactification of $X$.

## Expansion

Let $U$ be the set of all uniformly continuous functions $X \to [0, 1]$, let $i \colon X \to [0, 1]^U$ be the map $x \mapsto (f(x))_{f \in U}$, and let $sX$ be the closure of its image. It is compact by Tychonoff's theorem, and it is Hausdorff. The map $i$ is uniformly continuous for the uniformity of the product, because its coordinates are. On $sX$ this uniformity and the one given by the neighbourhoods of the diagonal induce the same topology, so by the theorem of Heine and Cantor they are equal. Let $g \colon X \to K$ be as in the statement, and let $C$ be the set of all continuous functions $K \to [0, 1]$. Since $K$ is normal, by Urysohn's lemma the map $e \colon K \to [0, 1]^C$, $y \mapsto (c(y))_{c \in C}$, is injective, so it is a homeomorphism onto a closed subset. For $c \in C$ the function $c \circ g$ is in $U$, since $c$ is uniformly continuous. The continuous map $[0, 1]^U \to [0, 1]^C$ that sends $(t_f)_f$ to $(t_{c \circ g})_c$ sends $i(x)$ to $e(g(x))$. Hence it maps $sX$ into the closed set $e(K)$, and composition with the inverse of $e$ gives $\hat g$. It is unique, because $i(X)$ is dense in $sX$ and $K$ is Hausdorff. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Samuel's article for the compactification of a uniform space, compare the construction and the statement with it, in particular the separation axioms, and give the place.

## Depends on

- [Neighbourhoods of the diagonal as entourages](uniformity-from-a-compact-r1-topology/neighbourhoods-of-the-diagonal-as-entourages.md), for the uniformity of a compact Hausdorff space
- [Compact space](../topological-spaces/compact-space.md), for $sX$ and $K$
- [Hausdorff space](../general-topology/hausdorff-separation/hausdorff-space.md), for $sX$ and $K$
- [Dense subset of a topological space](../topological-spaces/open-and-closed-sets/dense-subset.md), for the image of $i$
- [Continuous map between topological spaces](../topological-spaces/continuous-map.md), for $\hat g$
- [Uniform continuity of a function on a subset](uniform-continuity-real.md), for uniformly continuous maps, here on the whole space

## Proof depends on

- [Tychonoff's theorem](../compactness/tychonoff-theorem.md), for the compactness of the cube
- [Products of Hausdorff spaces are Hausdorff](../general-topology/hausdorff-separation/products-hausdorff.md), for the cube
- [A closed subset of a compact space is compact](../compactness/closed-subset-compact.md), for $sX$
- [Testing uniform continuity coordinate by coordinate](uniform-continuity-into-a-product/testing-uniform-continuity-coordinate-by-coordin.md), for the map $i$
- [Continuity on a compact uniform space implies uniform continuity](the-heine-cantor-theorem/continuity-on-a-compact-uniform-space-implies-un.md), for the two uniformities on $sX$ and for the functions in $C$
- [Urysohn's lemma](../general-topology/urysohn-lemma.md), for the injectivity of $e$
- [A continuous map from a compact space to a Hausdorff space is closed](../compactness/maps-from-compact-to-hausdorff/closed-map.md), for closedness of $e(K)$
- [Continuous maps into a Hausdorff space that agree on a dense set are equal](../general-topology/hausdorff-separation/continuous-maps-agree-on-dense.md), for the uniqueness of $\hat g$
- [Closure of a subset](../topological-spaces/open-and-closed-sets/closure-of-subset.md), for $sX$ as the closure of the image of $i$
- [The closure of a subset of a topological space is closed](../topological-spaces/closure-is-closed.md), for $sX$ as a closed subset of the cube
- [A map into a product space is continuous iff each coordinate function is continuous](../topological-spaces/subspace-quotient-and-dependent-product-topologi/continuous-into-product-iff-coordinates.md), for the map $e$ and the map between the two cubes
- [Homeomorphisms from a compact space to a Hausdorff space](../compactness/maps-from-compact-to-hausdorff/homeomorphism-criterion.md), for $e \colon K \to e(K)$
- [Product topology](../topological-spaces/subspace-quotient-and-dependent-product-topologi/product-topology.md), for the cubes

## Sources

- P. Samuel, *Ultrafilters and compactification of uniform spaces*, Transactions of the American Mathematical Society 64 (1948), 100–132 (not read; unverified).
