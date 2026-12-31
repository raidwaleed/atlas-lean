# Streams over a finite schema

Fix the discrete, linearly ordered time domain $\mathbb{N} = \{0, 1, 2, \dots\}$, where $0$ is the
earliest time instant. Let $A$ be a type of attributes, $D$ a type of values, and $U$ a finite set
of attributes (a schema). As in
[Bag relations and bag relational algebra](../bags-and-nulls/bag-relations-and-bag-relational-algebra.md),
write $\operatorname{Tup}(U)$ for the type of tuples defined exactly on $U$. Neither
$A$ nor $D$ need be finite.

A **stream** $S$ over schema $U$ is a (possibly infinite) bag (multiset) of elements
$(s, \tau) \in \operatorname{Tup}(U) \times \mathbb{N}$, represented by a multiplicity function
$m_S : \operatorname{Tup}(U) \times \mathbb{N} \to \mathbb{N}$, such that for every
$\tau \in \mathbb{N}$ the set $\{s \in \operatorname{Tup}(U) : m_S(s, \tau) \ne 0\}$ is finite.
The timestamp $\tau$ is not an attribute of $U$.

See [Stream at a time instant](stream-at-a-time-instant.md) for the elements of a stream with a
given timestamp. See [Stream up to a time instant](stream-up-to-a-time-instant.md) for its elements
with timestamps up to a given one. See
[Time-varying relations over a finite schema](time-varying-relations.md) for relations that vary
with time.

## Sources

- A. Arasu, S. Babu and J. Widom, *The CQL continuous query language: semantic foundations and query
  execution*, The VLDB Journal 15(2) (2006), 121–142, §4 (Definitions 1 and 2, p. 124) and §5
  (p. 125), doi:10.1007/s00778-004-0147-z.
  <https://www.microsoft.com/en-us/research/wp-content/uploads/2016/02/cql.pdf>
- A. Arasu and J. Widom, *A denotational semantics for continuous queries over streams and
  relations*, ACM SIGMOD Record 33(3) (2004), 6–11, §2 (Definitions 2.1 and 2.2) and §3.1,
  doi:10.1145/1031570.1031572.
