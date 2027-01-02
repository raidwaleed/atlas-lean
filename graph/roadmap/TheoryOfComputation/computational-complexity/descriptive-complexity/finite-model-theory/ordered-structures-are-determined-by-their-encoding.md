# Ordered finite structures are determined by their encoding up to isomorphism

Let $\sigma$ be an ordered finite relational signature with the symbols $<, R_1, \dots, R_m$, where $R_j$ has arity $r_j$, and let $\operatorname{enc}$ be the
[binary encoding](binary-encoding-of-ordered-finite-structures.md) of ordered finite $\sigma$-structures.

1. Two ordered finite $\sigma$-structures $\mathfrak A$ and $\mathfrak B$ satisfy $\operatorname{enc}(\mathfrak A) = \operatorname{enc}(\mathfrak B)$ if and only if they are
   isomorphic. In this case there is exactly one isomorphism from $\mathfrak A$ to $\mathfrak B$: it maps the element at each position of the order of
   $\mathfrak A$ to the element at the same position in $\mathfrak B$.
2. For $n \ge 1$ a word over $\{0, 1\}$ is the encoding of an ordered $\sigma$-structure with $n$ elements if and only if it has the form $1^n\, 0\, u$ with
   $|u| = n^{r_1} + \dots + n^{r_m}$.

So the set of all encodings is decidable, and $\mathfrak A \mapsto \operatorname{enc}(\mathfrak A)$ gives a bijection from the isomorphism classes of ordered finite
$\sigma$-structures onto it.

## Depends on

- [Binary encoding of ordered finite structures](binary-encoding-of-ordered-finite-structures.md)
- [First-order logic on finite structures and the queries it defines](first-order-logic-on-finite-structures.md), for structures and isomorphisms

## Proof depends on

None.

## Expansion

The statement and its proof are derived here; no further steps need pages.

## Sources

- The statement and its proof are derived here.
