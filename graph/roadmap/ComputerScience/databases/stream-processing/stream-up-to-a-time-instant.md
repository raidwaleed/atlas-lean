# Stream up to a time instant

Let $S$ be a [stream](streams-and-time-varying-relations.md) over a finite schema $U$ on the time
domain $\mathbb{N}$, with multiplicity function
$m_S : \operatorname{Tup}(U) \times \mathbb{N} \to \mathbb{N}$, and let $\tau \in \mathbb{N}$.

**$S$ up to $\tau$** is the bag of elements of $S$ with timestamp at most $\tau$. Its multiplicity
function is

$$
(s, \tau') \mapsto
\begin{cases}
m_S(s, \tau') & \text{if } \tau' \le \tau, \\
0 & \text{if } \tau' > \tau.
\end{cases}
$$

See [Stream at a time instant](stream-at-a-time-instant.md) for the elements with timestamp
$\tau$. See [Time-varying relation up to a time instant](time-varying-relation-up-to-a-time-instant.md)
for the corresponding notion for relations.

## Sources

- A. Arasu, S. Babu and J. Widom, *The CQL continuous query language: semantic foundations and query
  execution*, The VLDB Journal 15(2) (2006), 121–142, §4 (Definitions 1 and 2, p. 124) and §5
  (p. 125), doi:10.1007/s00778-004-0147-z.
  <https://www.microsoft.com/en-us/research/wp-content/uploads/2016/02/cql.pdf>
- A. Arasu and J. Widom, *A denotational semantics for continuous queries over streams and
  relations*, ACM SIGMOD Record 33(3) (2004), 6–11, §2 (Definitions 2.1 and 2.2) and §3.1,
  doi:10.1145/1031570.1031572.
