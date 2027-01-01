# The Rao bound for orthogonal arrays

Let $s \ge 1$, $k \ge t \ge 1$ and $\lambda \ge 1$ be integers. An *orthogonal array* of strength $t$ and index $\lambda$ with $k$ columns and $s$ symbols is an array with $N$ rows and $k$ columns whose entries belong to a set of $s$ symbols, such that in any $t$ different columns each of the $s^t$ possible $t$-tuples of symbols occurs in exactly $\lambda$ rows. So $N = \lambda s^t$. Rows may be repeated.

For every such array the number $N$ of rows satisfies the following bounds.

- If $t = 2u$ is even, then

    $$N \ge \sum_{i=0}^{u} \binom{k}{i} (s-1)^i.$$

- If $t = 2u + 1$ is odd, then

    $$N \ge \sum_{i=0}^{u} \binom{k}{i} (s-1)^i + \binom{k-1}{u} (s-1)^{u+1}.$$

Here $(s-1)^0 = 1$ also for $s = 1$.

## Expansion

For $s = 1$ both right-hand sides are $1$. Let $s \ge 2$, and choose real functions $f_1, \dots, f_{s-1}$ on the set of symbols, none of them zero, whose values sum to $0$ and which are pairwise orthogonal. For a set $I$ of columns and a map $e \colon I \to \{1, \dots, s-1\}$ consider the vector in $\mathbb{R}^N$ whose entry at the row $r$ is the product of the numbers $f_{e(i)}(r_i)$ with $i \in I$. If $I$ and $J$ have together at most $t$ columns, then, by the strength of the array, the vectors for $(I, e)$ and $(J, g)$ are orthogonal unless $I = J$ and $e = g$, and none of them is zero. For $t = 2u$ take all sets $I$ with at most $u$ columns. For $t = 2u + 1$ take in addition the sets with $u + 1$ columns that contain the first column. These vectors are linearly independent, so there are at most $N$ of them. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Rao's article and in the book of Hedayat, Sloane and Stufken for the bounds on the number of rows of an orthogonal array, compare the statement with them, in particular the roles of rows and columns, and give the places.

## Depends on

None.

## Proof depends on

None.

## Sources

- C. R. Rao, "Factorial experiments derivable from combinatorial arrangements of arrays", *Supplement to the Journal of the Royal Statistical Society* 9 (1947), 128–139 (not read; unverified).
- A. S. Hedayat, N. J. A. Sloane and J. Stufken, *Orthogonal Arrays: Theory and Applications*, Springer, 1999 (not read; unverified).
