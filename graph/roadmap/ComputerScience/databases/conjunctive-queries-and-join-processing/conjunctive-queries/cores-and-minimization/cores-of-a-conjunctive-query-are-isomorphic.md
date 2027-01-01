# Cores of an admissible conjunctive query are isomorphic

Let $\mathbf S$ be a [relational schema](../schema.md) and let $q$ be a conjunctive query that is
[admissible](../admissible.md) over $\mathbf S$: its body has at least one atom, its head terms are variables, each of which
occurs in some body atom, and every body atom names a relation of $\mathbf S$ and has its arity. Constants may occur in the
body. Then any two [cores](../is-core.md) of $q$ are [isomorphic](../iso.md).

See [Every admissible conjunctive query has a core](every-conjunctive-query-has-a-core-and-cores-are-minimizations.md) for
the existence of cores.

## Remarks

By the theorem, the core of $q$ is unique up to renaming of variables, when the order and the repetitions of the atoms in a body
are ignored. Both claims hold for every [conjunctive query with constants](../query.md) $q$, admissible or not, since each
homomorphism between two cores of $q$ fixes the head variables and reaches all atoms of the other core (derived here). This is
not part of the formal statement.

## Proof sketch

Both cores are minimizations of $q$ over $\mathbf S$, since
[every core of an admissible conjunctive query is a minimization](cores-of-a-conjunctive-query-are-minimizations.md), and
[minimizations of a conjunctive query are isomorphic](minimizations-of-a-conjunctive-query-are-isomorphic.md).

## Sources

- M. Arenas, P. Barceló, L. Libkin, W. Martens and A. Pieris, *Database Theory: Querying Data*, preliminary version of 19 August 2022, open access at <https://github.com/pdm-book/community>, Corollary 16.9 (p. 129).
