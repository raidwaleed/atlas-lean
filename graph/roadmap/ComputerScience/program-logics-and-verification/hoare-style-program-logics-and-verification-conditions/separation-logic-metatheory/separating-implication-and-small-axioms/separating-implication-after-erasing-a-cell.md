# Separating implication after erasing a cell

Let $s:X\to\mathbb Z$ be a store on a set $X$ of variables and $h$ a heap, a finite partial map from addresses in $A$ to values in $V$. Assume decidable equality on $A$. Let $P$ be any assertion on such states, and let $e$ and $v$ map stores to addresses and values respectively.

Suppose $P(s,h)$ holds and the cell at $e(s)$ in $h$ contains $v(s)$. Let $h'$ be the heap obtained by erasing just that cell. Then the [separating implication](separating-implication.md) $(e \mapsto v) \mathrel{-\!\!\ast} P$ holds at $(s,h')$. That is, for every heap $k$ that consists of a single cell at $e(s)$ with value $v(s)$ and is disjoint from $h'$, $P$ holds at store $s$ on the union of $h'$ and $k$.

For the example $x \mapsto 16$, take $A=V=\mathbb Z$, a variable $x\in X$, and the expressions $e(s)=s(x)$ and $v(s)=16$.

## Sources

- J. C. Reynolds, *Separation logic: a logic for shared mutable data structures*, *Proceedings of the 17th Annual IEEE Symposium on Logic in Computer Science (LICS 2002)*, IEEE, 2002, Sections 2 and 3.
