# The Bush bound for orthogonal arrays of index one

Let $s \ge 2$ and $k \ge t \ge 2$ be integers. Suppose that there is an [orthogonal array](rao-bound-for-orthogonal-arrays.md) of strength $t$ and index $1$ with $k$ columns and $s$ symbols, that is, an array with $s^t$ rows and $k$ columns whose entries belong to a set of $s$ symbols, such that in any $t$ different columns each $t$-tuple of symbols occurs in exactly one row. Then

- $k \le t + 1$ if $s \le t$,
- $k \le s + t - 1$ if $s > t$, and
- $k \le s + t - 2$ if $s > t \ge 3$ and $s$ is odd.

## Expansion

Two different rows agree in at most $t - 1$ columns. Let $k \ge t + 2$, and omit columns so that $k = t + 2$. Take a row $R$ and a word $V$ that differs from $R$ only in the first column. For two columns $a$ and $b$ different from the first one there is a row that agrees with $V$ in the other $t$ columns, and it differs from $V$ in $a$ and in $b$. For a fixed column $a$ the $t$ possible columns $b$ give rows with different entries in the column $a$, all of them different from the entry of $V$; so $t \le s - 1$. This gives the first bound. Now let $k$ be arbitrary again. For strength $2$ the rows that agree with $R$ in one column, for the different columns, give $k (s - 1) \le s^2 - 1$, so $k \le s + 1$. The second bound follows by induction on $t$: keep the rows with one fixed symbol in the first column and omit this column. In the same way the third bound is reduced to $t = 3$ and $k = s + 2$. In that case each row different from $R$ agrees with $R$ in $0$ or $2$ columns. Choose two columns and in each of them a symbol different from the one of $R$. The $s$ rows with these two symbols agree with $R$ in $s$ places altogether, so $s$ is even. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Bush's article for the bounds on the number of constraints of an orthogonal array of index one, compare the statement with it, in particular the case of an odd number of symbols, and give the place.

## Depends on

- [The Rao bound for orthogonal arrays](rao-bound-for-orthogonal-arrays.md)

## Proof depends on

None.

## Related topics

- [Every $k$ coordinates of an MDS code are an information set](../../../InformationTheory/error-correcting-codes/mds-bijective-restrict.md)

## Sources

- K. A. Bush, "Orthogonal arrays of index unity", *Annals of Mathematical Statistics* 23 (1952), 426–434 (not read; unverified).
