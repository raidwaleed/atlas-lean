# Word layout of incoming and outgoing lists

Let $n,w$ be nonnegative integers, $V=\{0,\ldots,n-1\}$ and $W=\{0,1\}^w$ the set of words of
width $w$. Fix an edge relation on $V$ with outgoing rows $O_i$ and incoming rows $I_i$ in a
two-list representation. A word layout consists of:

- an injective encoding $e:V\to W$ of the vertex indices;
- an array of Boolean flags $b:V\to\{0,1\}$;
- two arrays of references $o,a:V\to W$, for outgoing and incoming lists respectively;
- a function $L$ assigning a finite list of vertices to each word, subject to
  $L(o(i))=O_i$ and $L(a(i))=I_i$ as ordered lists for every $i\in V$.

There is no separate injectivity condition on the reference arrays. At width zero there is one word, the empty string.
For $n=0$ the arrays have no entries, but $L$ still has domain $W$.

See [Incoming and outgoing lists for graph searches](incoming-and-outgoing-lists.md) for the two tables
and [Unit costs for two-list graph access](two-list-access-cost.md) for access charges.

## Remarks

For $n>2^w$ no injection $V\to W$ exists. This is not part of the definition.

## Sources

- P. Morin, *Open Data Structures: An Introduction*, Athabasca University Press, 2013, §1.4, pp. 18–19 (words), Chapter 12, pp. 247–248 (indices and node data), §12.2, pp. 252–255 (arrays of lists), and §12.3.1, pp. 256–257 (flags).
