# Triangular tables with a left marker and right blanks

Let a [triangular rule](triangular-rule.md) be given, with alphabet $\Lambda$, start letter $a$, blank $B$, left marker $\#$ and function $N$.

Its *table* has one row $x_i$ of length $i$ for each integer $i\ge 1$. Set $x_1[1]=a$. When reading row $i$, use $x_i[0]=\#$ and $x_i[j]=B$ for every $j>i$. Compute the entire next row from the old one:

$$
x_{i+1}[k]=N\bigl(x_i[k-1],x_i[k],x_i[k+1]\bigr),\qquad 1\le k\le i+1.
$$

See [Padding, last entries and avoidance of a triangular table](padding-last-entries-and-avoidance-of-a-triangular-table.md) for the last entry of each row and [Avoidance of forbidden letters in a triangular table](avoidance-of-forbidden-letters-in-a-triangular-table.md) for tables without forbidden letters.

## Sources

The table is defined here.
