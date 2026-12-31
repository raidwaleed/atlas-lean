# Relation budgets separating the remaining nonrecursive shape fragments

Consider satisfiability of nonrecursive sentences of shape constraint logic (SCL) over
arbitrary nonempty models, not only finite ones. A sentence combines targets with pointwise
shape definitions whose references to other shapes are acyclic. The base language allows
roles and their inverses as paths, and truth, equality to a constant, shape and filter
atoms, Boolean operations and existential path restrictions as constraints.

Fragment names list the features added to the base language:

- **S** composes paths in sequence.
- **Z** allows a path to be followed zero or one times, adding the identity relation.
- **A** takes the union of two paths.
- **E** compares the set of successors along a path with the set along one role for equality.
- **C** requires at least $n$ distinct successors along a path to satisfy a constraint,
  for a nonnegative integer $n$.

The other features of the wider language, transitive closure (**T**), property-pair
disjointness (**D**) and property-pair order (**O**), are not required here.

**Sentence satisfiability is undecidable** in each of the following fragments even with
the indicated upper bound on the number of distinct binary relation symbols:

| Fragment | Binary relation symbols |
| --- | ---: |
| SAC | 3 |
| SEC | 4 |
| SZAE | 8 |

These bounds are for sentences. They assert neither minimality nor the same bounds for
single constraint formulas. The separate SE result covers both formulas and sentences
without imposing any of these bounds.

**SHACL correspondence.** Under the correspondence between SCL sentences and SHACL
documents for RDF validation, satisfiability is likewise undecidable for the corresponding
nonrecursive SHACL fragments SE, SAC, SEC and SZAE. For example, E corresponds to
`sh:equals` and C to qualified value shapes.

## Depends on

- [The SCL base grammar, targets, nonrecursion and SE features](unbounded-model-satisfiability-with-only-sequence-paths-and-role-equality.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Quadrant tiling is undecidable](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/quadrant-tiling/quadrant-tiling-is-undecidable.md),
  using [undecidability of plane Wang tiling](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/the-tiling-problem-is-undecidable.md)
  and [the plane-to-quadrant reduction](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/quadrant-tiling/plane-and-quadrant-tilings.md).
- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)
- The encoding of a tile partition and horizontal and vertical matching constraints within
  each signature bound, the construction of a model from a tiling, and the extraction of
  a tiling from any model using the grid constraints for that fragment.
- The satisfiability-preserving correspondence between SCL sentences and SHACL documents.

## Expansion

For each bound, specify the permitted paths and constraints that yield a consistent grid
of tile labels on $\mathbb N\times\mathbb N$. Existence of horizontal and vertical successors
alone does not specify how the two routes to a grid point agree. Count every binary symbol
used by that encoding separately from those in the SE construction.

## Remarks

The source's claims beyond the statement above. For the base grammar alone, the source
reports EXPTIME-completeness of satisfiability.

## Sources

- Paolo Pareti, George Konstantinidis and Fabio Mogavero, *Satisfiability and containment
  of recursive SHACL*, *Journal of Web Semantics* 74 (2022), article 100721,
  [doi:10.1016/j.websem.2022.100721](https://doi.org/10.1016/j.websem.2022.100721),
  definition of SCL, table of SHACL components and SCL expressions, and the section on
  SCL satisfiability covering the base grammar, SE and the domino-based fragments
  (not read; unverified).
