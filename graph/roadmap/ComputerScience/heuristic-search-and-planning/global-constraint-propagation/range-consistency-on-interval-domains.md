# Range consistency and generalized arc consistency on interval domains

Let $V$ be a linearly ordered set in which every interval $[a,b]=\{v\in V:a\le v\le b\}$ is finite, for example $\mathbb Z$. Let $(x_i)_{i\in I}$ be a family of variables with values in $V$, let $C\subseteq V^I$ be a constraint on them, given as the set of its allowed tuples, and let $D$ give each variable $x_i$ a nonempty finite set $D(x_i)\subseteq V$.

Suppose that every domain is an interval: for every $i\in I$ there are $a,b\in V$ with $D(x_i)=[a,b]$. Then $C$ is [range consistent](range-consistency.md) on $D$ if and only if it is [generalized arc consistent](generalized-arc-consistency.md) on $D$, that is, for every $i\in I$ and every $v\in D(x_i)$ some $t\in C$ has $t_i=v$ and $t_j\in D(x_j)$ for every $j\in I$.

See [Interval support of a value in a constraint](interval-support.md) for the supports that range consistency uses.

## Proof sketch

If $D(x_j)=[a,b]$ is nonempty, then $\min D(x_j)=a$ and $\max D(x_j)=b$, so $\min D(x_j)\le t_j\le\max D(x_j)$ says that $t_j\in D(x_j)$. When this holds for every $j\in I$, the tuples that give an interval support of a value are the tuples that give a support of it, and the two consistency notions agree.
