# A countable code for a tracial theory

There is a sequence $(\sigma_j)_{j\in\mathbb N}$ of parameter-free continuous tracial sentences, independent of the algebra, such that every continuous tracial sentence can be approximated to arbitrary positive accuracy by one of them, uniformly over all tracial von Neumann algebras. One can use just rescaled real and imaginary traces of words in the variables and their adjoints as atoms, and continuous connectives given by multilinear interpolation of rational vertex values on finite regular grids.

In particular, put

$$
C(N)=\{(j,q)\in\mathbb N\times(\mathbb Q\cap[0,1]):q<\sigma_j^N\}.
$$

Then $C(N)=C(M)$ if and only if $\operatorname{Th}(N)=\operatorname{Th}(M)$. Every set-indexed family with pairwise different continuous theories has cardinality at most $2^{\aleph_0}$.

## Depends on

- [Continuous sentence values on tracial algebras](continuous-sentence-values-on-tracial-algebras.md)
- [Tracial von Neumann algebras and the 2-norm](../traces-quotients-and-corners/tracial-algebra.md)
- [Definition of countable types](../../../../../../SetTheory/sets-functions-relations/countable-types/definition-of-countable-types.md)
- [Power set of a subset of a fixed set](../../../../../../SetTheory/sets-functions-relations/power-set.md)
- [Cardinals as types up to bijection](../../../../../../SetTheory/cardinal-arithmetic/cardinal-numbers-and-cardinality/cardinals-as-types-up-to-bijection.md)
- [The continuum cardinal](../../../../../../SetTheory/cardinal-arithmetic/cardinality-of-the-continuum/the-continuum-cardinal.md)
- [Definition of embeddings of sorts](../../../../../../SetTheory/sets-functions-relations/functions-composition-and-inverses/embeddings-of-sorts/definition-of-embeddings-of-sorts.md)

## Proof depends on

- [Bounded linear operator between normed spaces, and its operator norm](../../../../../../Analysis/operator-theory/bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md)
- [Adjoint preserves the operator norm](../../../../../../Analysis/operator-theory/bounded-operators/douglas-factorization-lemma/norm-adjoint.md)
- [Positive operator on a real or complex inner product space](../../../../../../Analysis/operator-theory/bounded-operators/positive-operator-hilbert.md)
- [Cauchy–Schwarz inequality in an inner product space](../../../../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md)
- [Continuous map between topological spaces](../../../../../../Topology/topological-spaces/continuous-map.md)
- [Heine–Borel theorem: in a proper metric space, compact means closed and bounded](../../../../../../Topology/metric-spaces/heine-borel.md)
- [Continuity on a compact uniform space implies uniform continuity](../../../../../../Topology/uniform-spaces/the-heine-cantor-theorem/continuity-on-a-compact-uniform-space-implies-un.md)
- [Rational density in an Archimedean ordered field](../../../../../../SetTheory/number-systems/archimedean-property-of-the-real-line/rational-density.md)
- [Positive integer multiples in the real line](../../../../../../SetTheory/number-systems/archimedean-property-of-the-real-line/archimedean-positive-multiples.md)
- [Least upper bound of a subset](../../../../../../Order/ordered-sets/preorders-partial-orders-and-bounds/supremum.md)
- [Finite products of countable types are countable](../../../../../../SetTheory/sets-functions-relations/countable-sets/countable-finite-product.md)
- [Quadratic bound for encoding pairs](../../../../../../SetTheory/sets-functions-relations/tuple-shell-rank/exists-injective-pair-quadratic-bound.md)
- [Equality of functions on the whole domain](../../../../../../SetTheory/sets-functions-relations/functions-composition-and-inverses/equality-of-functions-on-the-whole-domain/equality-of-functions-on-the-whole-domain.md)

## Expansion

Expand terms into noncommutative polynomials before counting syntax. Their arbitrary complex coefficients occur in continuous functions of finitely many trace components. For a distance take the square root of the trace of a square of the form $z^*z$, cutting off negative inputs first. Approximate the resulting connectives, not the operator variables. Taking a supremum or infimum does not increase uniform error.

## Sources

- The statement and argument are derived here.
