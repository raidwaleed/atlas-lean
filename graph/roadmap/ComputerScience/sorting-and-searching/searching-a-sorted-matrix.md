# Comparisons needed to search a matrix with sorted rows and columns

Let $m, n \ge 1$, and number rows and columns from $1$. Call an $m \times n$ matrix $M$ with entries in a totally ordered set *sorted* if $M_{ij} \le M_{ij'}$ for $j \le j'$ and $M_{ij} \le M_{i'j}$ for $i \le i'$. To search for a key $x$ in $M$ means to find a pair $(i, j)$ with $M_{ij} = x$, or to report that there is none. A comparison takes a pair $(i, j)$ and tells which of $x < M_{ij}$, $x = M_{ij}$ and $x > M_{ij}$ holds.

1. There is an algorithm that searches for any key in any sorted $m \times n$ matrix with at most $m + n - 1$ comparisons.
2. Every deterministic algorithm that decides whether $x$ occurs in $M$, for all sorted $n \times n$ matrices $M$ of real numbers and all real $x$, and that learns about $x$ and $M$ only through such comparisons, makes at least $2n - 1$ comparisons on some input.

## Expansion

For the first part, compare $x$ with the entry in the top right corner of the part of the matrix that is left. If the entry is larger than $x$, its column can be left out; if it is smaller, its row can be left out. For the second part, take $M_{ij} = 2(i + j)$ and $x = 2n + 3$, which does not occur. Each of the $2n - 1$ entries with $i + j = n + 1$ or $i + j = n + 2$ can be replaced by $x$, one at a time, and the matrix stays sorted, so the algorithm has to compare $x$ with each of them. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Linial and Saks's article for the number of comparisons for a matrix with sorted rows and columns, compare the statement with it and give the place.

## Depends on

None.

## Proof depends on

None.

## Sources

- N. Linial and M. Saks, "Searching ordered structures", *Journal of Algorithms* 6(1) (1985), 86–103 (not read; unverified).
- D. Gries, *The Science of Programming*, Springer, 1981 (not read; unverified).
