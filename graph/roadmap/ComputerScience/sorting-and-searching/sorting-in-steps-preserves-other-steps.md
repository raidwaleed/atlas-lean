# An $h$-sorted sequence stays $h$-sorted when it is $k$-sorted

Let $n, h, k \ge 1$ be integers. A sequence $a_0, a_1, \dots, a_{n-1}$ of elements of a totally ordered set is *$h$-sorted* if $a_i \le a_{i+h}$ for every $i \ge 0$ with $i + h \le n - 1$. To *$k$-sort* a sequence means to rearrange, for each residue class modulo $k$, the elements whose indices lie in this class into nondecreasing order on the same indices.

If $a_0, \dots, a_{n-1}$ is $h$-sorted, and $b_0, \dots, b_{n-1}$ is obtained from it by $k$-sorting, then $b_0, \dots, b_{n-1}$ is $h$-sorted too.

## Expansion

Let $0 \le i$ and $i + h \le n - 1$, and let $r$ be the number of indices at most $i$ in the class of $i$ modulo $k$. It is enough to find $r$ elements $a_j$, with $j$ in this class, that are at most $b_{i+h}$. Count the elements in the class of $i + h$ that are at most $b_{i+h}$: at least $r$ of them have an index of $h$ or more, and the elements $h$ places before these are the elements wanted. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Knuth's book, in the section on Shellsort, for the theorem that $k$-sorting preserves the property of being $h$-sorted, compare the statement with it and give the place.

## Depends on

None.

## Proof depends on

None.

## Sources

- D. E. Knuth, *The Art of Computer Programming*, Volume 3: *Sorting and Searching*, second edition, Addison-Wesley, 1998 (not read; unverified).
