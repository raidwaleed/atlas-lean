# Every core of an admissible conjunctive query is a minimization

Let $\mathbf S$ be a [relational schema](../schema.md) and let $q$ be a conjunctive query that is
[admissible](../admissible.md) over $\mathbf S$: its body has at least one atom, its head terms are variables, each of which
occurs in some body atom, and every body atom names a relation of $\mathbf S$ and has its arity. Constants may occur in the
body. Then every [core](../is-core.md) of $q$ is a [minimization](../is-minimization.md) of $q$ over $\mathbf S$.

See [Every admissible conjunctive query has a core](every-conjunctive-query-has-a-core-and-cores-are-minimizations.md) for
the existence of cores.

## Remarks

The key step of the proof holds for every conjunctive query with constants $q_1$, not only for a core: if $q_1$ is equivalent
to a conjunctive query $q_2$ with fewer distinct atoms, then there is a query $q_3$ with the head of $q_1$, whose atoms form a
proper subset of the atoms of $q_1$, such that some homomorphism maps $q_1$ to $q_3$. Namely, by the
[homomorphism theorem](../contained-iff-hom-2.md) there are a homomorphism $h$ from $q_1$ to $q_2$ and a homomorphism $g$ from
$q_2$ to $q_1$, and $q_3$ has as its body the image of the body of $q_2$ under $g$. This body consists of atoms of $q_1$ and has
at most as many distinct atoms as $q_2$, and $h$ followed by $g$ maps $q_1$ to $q_3$.

So for every conjunctive query with constants $q$, admissible or not, each core of $q$ is equivalent to $q$ and has at most as
many distinct atoms as every conjunctive query with constants that is equivalent to $q$ (derived here). This is not part of the
formal statement.

## Proof sketch

Let $q'$ be a core of $q$. The identity is a homomorphism from $q'$ to $q$, and by definition there is one from $q$ to
$q'$, so $q$ and $q'$ are equivalent by the [homomorphism theorem](../contained-iff-hom-2.md). As $q$ is admissible over
$\mathbf S$ and there are homomorphisms in both directions, $q'$ is admissible over $\mathbf S$ too.

Suppose that some query $q''$ equivalent to $q'$ has fewer distinct atoms than $q'$. By the same theorem there are a
homomorphism $h$ from $q'$ to $q''$ and a homomorphism $g$ from $q''$ to $q'$. Let $q_3$ be the query with the head of
$q'$ whose body is the image of the body of $q''$ under $g$. Its atoms are atoms of $q'$, and it has at most as many
distinct atoms as $q''$, so they form a proper subset of the atoms of $q'$. The composite of $h$ and $g$ is a homomorphism
from $q'$ to $q_3$, which contradicts the definition of a core.

## Sources

- M. Arenas, P. Barceló, L. Libkin, W. Martens and A. Pieris, *Database Theory: Querying Data*, preliminary version of 19 August 2022, open access at <https://github.com/pdm-book/community>, Proposition 16.4 and Lemma 16.5 (p. 126).
