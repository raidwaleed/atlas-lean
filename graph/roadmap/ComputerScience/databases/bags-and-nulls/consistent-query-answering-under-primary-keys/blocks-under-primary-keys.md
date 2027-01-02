# Blocks under primary keys

Let $F$ be a set whose elements are called facts, and let $\kappa \colon F \to K$ be any map from $F$ to a set $K$;
call $\kappa(f)$ the key of the fact $f$. Let $db \subseteq F$ be a set of facts, finite or infinite. For a fact
$f \in F$, the **block** of $f$ in $db$ is the set of the facts of $db$ with the key of $f$:

$$
\{g \in db : \kappa(g) = \kappa(f)\}.
$$

The fact $f$ need not belong to $db$.

See [Databases with primary keys](databases-with-primary-keys.md) for the facts and the key-equality of a database
schema, and [Repairs under primary keys](blocks-and-repairs-under-primary-keys.md) for repairs.

## Remarks

The source's claims beyond the statement above.

- For a database $db$ over a schema with primary keys, the key of a fact $R(a_1, \dots, a_n)$ is the relation name $R$
  together with the tuple $(a_1, \dots, a_k)$, where $\{1, \dots, k\}$ is the primary key of $R$. Key-equality is an
  equivalence relation on the facts of $db$, and its equivalence classes are the blocks of the facts $f \in db$. A
  block of $db$ is one of these classes.
- An $R$-block is a block of $db$ whose facts have the relation name $R$.
- The blocks of $db$ are nonempty, so the empty database has no block.

## Sources

- P. Koutris and J. Wijsen, *Consistent query answering for primary keys in logspace*, 22nd International Conference on Database Theory (ICDT 2019), LIPIcs 127, Article 23, Section 3, the paragraphs on atoms and key-equal facts and on databases, blocks and repairs (p. 23:4). <https://doi.org/10.4230/LIPIcs.ICDT.2019.23>
- J. Wijsen, *Foundations of query answering on inconsistent databases*, SIGMOD Record 48(3), 2019, Section 5.1 (key-equal facts, and blocks as the equivalence classes of key-equality), pp. 11–12. <https://sigmodrecord.org/publications/sigmodRecord/1909/pdfs/03_Principles_Wijsen.pdf>

## Related topics

- [Repairs are block selections](../repairs-are-block-selections.md)
