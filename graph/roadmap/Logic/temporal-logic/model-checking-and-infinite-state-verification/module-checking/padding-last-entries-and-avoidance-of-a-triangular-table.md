# Padding, last entries and avoidance of a triangular table

Let a [triangular rule](triangular-rule.md) be given, with start letter $a$, blank $B$, function $N$ and set $E$ of forbidden letters, and let $x_i[k]$ be the entries of its [table](triangular-tables-with-a-left-marker-and-right-blanks.md).

1. Beyond the end of each row the table reads blank: $x_i[j]=B$ for all $i\ge 1$ and $j>i$.
2. The last entry of each new row uses the triple of the old last entry and two blanks: $x_{i+1}[i+1]=N(x_i[i],B,B)$ for every $i\ge 1$.
3. The table [avoids](avoidance-of-forbidden-letters-in-a-triangular-table.md) $E$ if and only if $a\notin E$ and $x_i[k]\notin E$ for every $i\ge 2$ and $1\le k\le i$.

## Sources

The statement is derived here.
