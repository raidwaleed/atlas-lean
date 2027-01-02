# Every admissible conjunctive query has a core

Let $\mathbf S$ be a [relational schema](../schema.md) and let $q$ be a conjunctive query that is
[admissible](../admissible.md) over $\mathbf S$: its body has at least one atom, its head terms are variables, each of which
occurs in some body atom, and every body atom names a relation of $\mathbf S$ and has its arity. Constants may occur in the
body. Then $q$ has at least one [core](../is-core.md) that is admissible over $\mathbf S$.

See [Every core of an admissible conjunctive query is a minimization](cores-of-a-conjunctive-query-are-minimizations.md) and
[Cores of an admissible conjunctive query are isomorphic](cores-of-a-conjunctive-query-are-isomorphic.md) for two properties
of cores, and [Minimizations and cores of conjunctive queries](minimizations-and-cores-of-conjunctive-queries.md) for an
example.

## Remarks

Every [conjunctive query with constants](../query.md) $q$ has at least one core, admissible or not: among the queries with the
head of $q$ whose atoms are atoms of $q$ and to which $q$ has a homomorphism, every one with the fewest distinct atoms is a core
of $q$ (derived here). This is not part of the formal statement.

## Sources

- M. Arenas, P. Barceló, L. Libkin, W. Martens and A. Pieris, *Database Theory: Querying Data*, preliminary version of 19 August 2022, open access at <https://github.com/pdm-book/community>, Proposition 16.4 and Lemma 16.5 (p. 126).
