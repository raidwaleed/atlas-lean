# Time-varying relation up to a time instant

Let $R$ be a [time-varying relation](time-varying-relations.md) over a finite schema $U$ on the time
domain $\mathbb{N}$, and let $\tau \in \mathbb{N}$.

**$R$ up to $\tau$** is the finite family $(R(\tau'))_{0 \le \tau' \le \tau}$ of its instantaneous
relations at the instants $0, 1, \dots, \tau$.

See [Stream up to a time instant](stream-up-to-a-time-instant.md) for the corresponding notion for
streams.

## Sources

- A. Arasu, S. Babu and J. Widom, *The CQL continuous query language: semantic foundations and query
  execution*, The VLDB Journal 15(2) (2006), 121–142, §4 (Definitions 1 and 2, p. 124) and §5
  (p. 125), doi:10.1007/s00778-004-0147-z.
  <https://www.microsoft.com/en-us/research/wp-content/uploads/2016/02/cql.pdf>
- A. Arasu and J. Widom, *A denotational semantics for continuous queries over streams and
  relations*, ACM SIGMOD Record 33(3) (2004), 6–11, §2 (Definitions 2.1 and 2.2) and §3.1,
  doi:10.1145/1031570.1031572.
