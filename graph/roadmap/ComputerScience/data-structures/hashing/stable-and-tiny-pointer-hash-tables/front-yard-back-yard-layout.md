# Storage layout of a front-yard/back-yard hash table

Let $U$ be any type of keys. A table has a number of bins $r\in\mathbb{N}$, a common bin capacity $C\in\mathbb{N}$ and a hash function $h:U\to I$, where $I=\{i\in\mathbb{N}:i < r\}$. The front yard consists of a finite set $F_i\subseteq U$ for each $i\in I$. The back yard is a finite set $B\subseteq U$.

For each bin $i\in I$ the following conditions must hold:

- Every key $x\in F_i$ satisfies $h(x)=i$.
- The bin holds at most $C$ keys: $|F_i|\le C$.
- The bin and the back yard are disjoint: $F_i\cap B=\varnothing$.

In particular, if $C=0$ then every bin is empty. Likewise, if $r=0$, the hash function can exist only when $U$ is empty.

For insertion, lookup and sizing, see [Front-yard and back-yard hash table design](front-yard-back-yard-paradigm.md).

## Sources

- Michael A. Bender, Alex Conway, Martín Farach-Colton, William Kuszmaul, Guido Tagliavini, "Iceberg Hashing: Optimizing Many Hash-Table Criteria at Once", Journal of the ACM 70(6) (2023), arXiv:2109.04548.
