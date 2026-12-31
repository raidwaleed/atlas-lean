# Stream at a time instant

Let $S$ be a [stream](streams-and-time-varying-relations.md) over a finite schema $U$ on the time
domain $\mathbb{N}$, with multiplicity function
$m_S : \operatorname{Tup}(U) \times \mathbb{N} \to \mathbb{N}$, and let $\tau \in \mathbb{N}$.

**$S$ at $\tau$** is the finite
[bag relation](../bags-and-nulls/bag-relations-and-bag-relational-algebra.md) on $U$ given by
$s \mapsto m_S(s, \tau)$.

See [Stream up to a time instant](stream-up-to-a-time-instant.md) for the elements with timestamp at
most $\tau$.

## Sources

- A. Arasu, S. Babu and J. Widom, *The CQL continuous query language: semantic foundations and query
  execution*, The VLDB Journal 15(2) (2006), 121–142, §4 (Definitions 1 and 2, p. 124) and §5
  (p. 125), doi:10.1007/s00778-004-0147-z.
  <https://www.microsoft.com/en-us/research/wp-content/uploads/2016/02/cql.pdf>
- A. Arasu and J. Widom, *A denotational semantics for continuous queries over streams and
  relations*, ACM SIGMOD Record 33(3) (2004), 6–11, §2 (Definitions 2.1 and 2.2) and §3.1,
  doi:10.1145/1031570.1031572.
