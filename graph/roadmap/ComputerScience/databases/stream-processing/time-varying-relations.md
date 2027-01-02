# Time-varying relations over a finite schema

Fix the time domain $\mathbb{N} = \{0, 1, 2, \dots\}$. Let $A$ be a type of attributes, $D$ a type
of values, and $U$ a finite set of attributes (a schema). As in
[Bag relations and bag relational algebra](../bags-and-nulls/bag-relations-and-bag-relational-algebra.md),
write $\operatorname{Tup}(U)$ for the type of tuples defined exactly on $U$, and define a bag
relation on $U$ to be a finitely supported function $\operatorname{Tup}(U) \to \mathbb{N}$. Neither
$A$ nor $D$ need be finite.

A **time-varying relation** (or simply **relation**) $R$ over schema $U$ is a map sending each time
instant $\tau \in \mathbb{N}$ to a bag relation $R(\tau)$ on $U$. The bag relation $R(\tau)$ is
called the *instantaneous relation* at $\tau$, or *$R$ at $\tau$*.

See [Time-varying relation up to a time instant](time-varying-relation-up-to-a-time-instant.md)
for the family of the instantaneous relations up to a given instant. See
[Streams over a finite schema](streams-and-time-varying-relations.md) for bags of
timestamped tuples.

## Sources

- A. Arasu, S. Babu and J. Widom, *The CQL continuous query language: semantic foundations and query
  execution*, The VLDB Journal 15(2) (2006), 121–142, §4 (Definitions 1 and 2, p. 124) and §5
  (p. 125), doi:10.1007/s00778-004-0147-z.
  <https://www.microsoft.com/en-us/research/wp-content/uploads/2016/02/cql.pdf>
- A. Arasu and J. Widom, *A denotational semantics for continuous queries over streams and
  relations*, ACM SIGMOD Record 33(3) (2004), 6–11, §2 (Definitions 2.1 and 2.2) and §3.1,
  doi:10.1145/1031570.1031572.
