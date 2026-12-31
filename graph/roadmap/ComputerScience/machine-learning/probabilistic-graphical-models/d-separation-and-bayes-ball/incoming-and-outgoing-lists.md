# Incoming and outgoing lists for graph searches

Let $n\ge 0$ be an integer and $E$ a directed edge relation on $V=\{0,\ldots,n-1\}$.
An incoming and outgoing list representation of $E$ consists of two
[directed adjacency graphs](../../../graph-algorithms/traversal-and-connectivity/adjacency-list/directed-adjacency.md)
on $V$. Each has its own enumeration of all vertices without repetition and one ordered list per
vertex. Write $O_i$ for the outgoing list at $i$ in the first table and $I_i$ for the incoming
list at $i$ in the second. Neither list may contain a repeated entry, and for every $i,j\in V$,

$$
j\in O_i\ \Longleftrightarrow\ (i,j)\in E,
\qquad
j\in I_i\ \Longleftrightarrow\ (j,i)\in E.
$$

In particular, a row with no edges in its direction is empty. For $n=0$ both enumerations are
empty and there are no rows.

See [Word layout of incoming and outgoing lists](two-list-word-layout.md) for storage and
[Unit costs for two-list graph access](two-list-access-cost.md) for the cost convention.

## Sources

- P. Morin, [*Open Data Structures: An Introduction*](https://www.aupress.ca/app/uploads/120226_99Z_Morin_2013-Open_Data_Structures.pdf), Athabasca University Press, 2013, §1.4, pp. 18–19 (word operations), Chapter 12, pp. 247–248 (indices and node data), §12.2, pp. 252–255 (array of lists, list access and the second array), and §12.3.1, pp. 256–257 (flags and scanning).
- D. Geiger, T. Verma and J. Pearl, [*Identifying Independence in Bayesian Networks*](https://ftp.cs.ucla.edu/pub/stat_ser/r116-reprint.pdf), Networks 20 (1990), §5, Algorithm 2 and the analysis after Theorem 13, pp. 529–530 (incoming and outgoing lists for separation queries).
