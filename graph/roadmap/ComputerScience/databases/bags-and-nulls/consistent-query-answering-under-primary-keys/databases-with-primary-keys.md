# Databases with primary keys

Fix an infinite set $\mathbf{dom}$ of constants with a total order $\le$, and a database schema: a finite set of
relation names, where each relation name $R$ has an arity $n \ge 1$ and a primary key $\{1, \dots, k\}$ with
$1 \le k \le n$, its first $k$ positions.

- A **fact** $R(a_1, \dots, a_n)$ is a relation name $R$ of arity $n$ applied to $n$ constants
  $a_1, \dots, a_n \in \mathbf{dom}$.
- A **database** is a finite set of facts whose relation names belong to the schema.
- Two facts are **key-equal** if they have the same relation name $R$ and agree on the first $k$ positions, where
  $\{1, \dots, k\}$ is the primary key of $R$.

The definition does not require a database to satisfy its primary keys: a database that contains two distinct key-equal
facts violates them.

See [Blocks under primary keys](blocks-under-primary-keys.md) for the classes of key-equal facts of a database, and
[Repairs under primary keys](blocks-and-repairs-under-primary-keys.md) for its maximal subsets without two distinct
key-equal facts.

## Depends on

- [Schema](../../conjunctive-queries-and-join-processing/conjunctive-queries/schema.md), for a finite set of relation names with arities; this page adds a
  primary key to each relation name.

## Proof depends on

None.

## Sources

- P. Koutris and J. Wijsen, *Consistent query answering for primary keys in logspace*, 22nd International Conference on Database Theory (ICDT 2019), LIPIcs 127, Article 23, Section 3, the infinite totally ordered set of constants (p. 23:3), and the paragraphs on atoms and key-equal facts and on databases, blocks and repairs (p. 23:4). <https://doi.org/10.4230/LIPIcs.ICDT.2019.23>
- J. Wijsen, *Foundations of query answering on inconsistent databases*, SIGMOD Record 48(3), 2019, Section 5.1 (key dependencies, primary keys and key-equal facts), pp. 11–12. <https://sigmodrecord.org/publications/sigmodRecord/1909/pdfs/03_Principles_Wijsen.pdf>
