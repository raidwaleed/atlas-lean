# Repairs under primary keys

Let $F$ be a set whose elements are called facts, and let $\kappa \colon F \to K$ be any map from $F$ to a set $K$;
call $\kappa(f)$ the key of the fact $f$. Let $db \subseteq F$ be a set of facts, finite or infinite.

- A set of facts is **consistent** if no two distinct facts in it have the same key.
- A **repair** of $db$ is a consistent subset $r \subseteq db$ that is maximal under inclusion: no consistent subset of
  $db$ strictly contains $r$.

See [Databases with primary keys](databases-with-primary-keys.md) for the facts and the key-equality of a database
schema, and [Blocks under primary keys](blocks-under-primary-keys.md) for the set of the facts of $db$ with the key of a
given fact.

## Remarks

The source's claims beyond the statement above.

- For a database $db$ over a schema with primary keys, the key of a fact $R(a_1, \dots, a_n)$ is the relation name $R$
  together with the tuple $(a_1, \dots, a_k)$, where $\{1, \dots, k\}$ is the primary key of $R$. Two facts have the
  same key exactly when they are key-equal, so a set of facts is consistent exactly when no two distinct facts in it
  are key-equal.
- The set of repairs of $db$ is written $\mathrm{rset}(db)$.
- The empty database has exactly one repair, the empty set.

## Sources

- P. Koutris and J. Wijsen, *Consistent query answering for primary keys in logspace*, 22nd International Conference on Database Theory (ICDT 2019), LIPIcs 127, Article 23, Section 3, the paragraphs on atoms and key-equal facts and on databases, blocks and repairs (p. 23:4). <https://doi.org/10.4230/LIPIcs.ICDT.2019.23>

## Related topics

- [Repairs are block selections](../repairs-are-block-selections.md)
