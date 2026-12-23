# A map of simply connected spaces inducing isomorphisms on integral homology is a weak homotopy equivalence

Let $X$ and $Y$ be [simply connected spaces](simply-connected.md) (in particular nonempty and path-connected) and let $f\colon X \to Y$ be a continuous map. Suppose that for every $n \ge 0$ the induced homomorphism $f_*\colon H_n(X) \to H_n(Y)$ on [integral singular homology](../homology-cohomology/hurewicz-theorem/integral-homology.md) is an isomorphism. Then $f$ is a [weak homotopy equivalence](../homotopy-theory/higher-homotopy-groups/weak-homotopy-equivalence.md): for every $x_0 \in X$ and every $n \ge 1$ the homomorphism $f_*\colon \pi_n(X, x_0) \to \pi_n(Y, f(x_0))$ is an isomorphism (and $f$ is a bijection on path components, both spaces having one).

No CW structure is assumed on $X$ or $Y$.

## Related topics

- [A map of simply connected CW complexes inducing isomorphisms on integral homology is a homotopy equivalence](homology-isomorphism-of-simply-connected-cw-complexes.md), the form for CW complexes.

## Depends on

- [Simply connected space](simply-connected.md)
- [Integral singular homology](../homology-cohomology/hurewicz-theorem/integral-homology.md)
- [Weak homotopy equivalence](../homotopy-theory/higher-homotopy-groups/weak-homotopy-equivalence.md)

## Proof depends on

- [Mapping cylinder](../homotopy-theory/mapping-cylinders/mapping-cylinder.md)
- [The mapping cylinder deformation retracts onto its target](../homotopy-theory/mapping-cylinders/deformation-retraction.md)
- [A homotopy equivalence between topological spaces induces isomorphisms on all singular homology groups](../homology-cohomology/singular-homology/homotopy-equivalence-homology-isomorphism.md)
- [A homotopy equivalence f: X → Y induces isomorphisms π_n(X, x_0) → π_n(Y, f(x_0)) for every n and every basepoint](../../not-yet-classified/basepoint-change/map-of-eq-monoid-hom-bijective-of-homoto.md)
- [Long exact sequence of a pair in singular homology](../homology-cohomology/singular-homology/homology-long-exact-sequence-pair.md)
- [Long exact sequence of homotopy groups of a pair](../homotopy-theory/higher-homotopy-groups/homotopy-les-pair.md)
- [Relative Hurewicz theorem: if (X, A) is (n−1)-connected with A simply connected and nonempty and n ≥ 2, then H_i(X, A) = 0 for i < n and the Hurewicz map π_n(X, A) → H_n(X, A) is an isomorphism](../homology-cohomology/hurewicz-theorem/relative-hurewicz-theorem.md), applied to the mapping cylinder of $f$ and the copy of $X$ in it

## Expansion

Compare with Hatcher's proof of the form for CW complexes, cited below.

## Sources

- A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, §4.2, Corollary 4.33, p. 367 (not read; unverified), for the form for CW complexes.

The form for arbitrary simply connected spaces and its proof are derived here.
