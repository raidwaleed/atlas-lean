# First-order logic and plain play

Fix an integer $k\ge 1$ and two finite structures with nonempty domains over the same
relational signature. Compare agreement on first-order sentences using at most $k$ variable
names, without counting, to a winning strategy for player II in the plain $k$-pebble game
from the empty position.

Let $\mathcal A,\mathcal B$ be the structures, with domains $A,B$, and use the names
$x_1,\ldots,x_k$ for both free and bound variables of the fragment $L^k$. Let $0\le s\le k$
be an integer, and choose tuples $(a_1,\ldots,a_s)\in A^s$ and $(b_1,\ldots,b_s)\in B^s$,
allowing repeated entries. Start the plain game with label $j$ on $(a_j,b_j)$ for
$1\le j\le s$ and all other labels off the board.

**Theorem.** Player II has a winning strategy in the plain $k$-pebble game from this position
if and only if, for every $L^k$ formula $\varphi$ with free variables among
$x_1,\ldots,x_s$,

$$
\mathcal A\models\varphi[a_1,\ldots,a_s]\quad\Longleftrightarrow\quad
\mathcal B\models\varphi[b_1,\ldots,b_s],
$$

where $x_j$ is interpreted by $a_j$ in $\mathcal A$ and by $b_j$ in $\mathcal B$. For $s=0$
this says that II wins from the empty position exactly when $\mathcal A\equiv_L^k\mathcal B$.
A winning strategy must keep every position a local isomorphism in plays of any length; the
finiteness of the structures is used in the direction from agreement to a strategy.

## Depends on

- [Equivalence in $k$-variable first-order logic](../variable-equivalence.md)
- [The plain $k$-pebble game](../plain-game.md)

## Proof depends on

None.

## Expansion

Check both directions of the theorem, for sentences and with two distinguished tuples, against
Theorem 2.1 and the paragraph on tuple starts in the source below, and against an independent
published proof, such as the one on pebble games in Chapter 11 of Libkin's book, with exact
locators. The bound is on the number of reusable labels, not on the rounds as in
the [Ehrenfeucht–Fraïssé game](../../finite-model-theory/ehrenfeuchtfraisse-theorem.md).

## Sources

- M. Grohe and M. Otto, [*Pebble Games and Linear Equations*](https://arxiv.org/pdf/1204.1990v3),
  *Journal of Symbolic Logic* 80(3) (2015), 797–844. Locators in arXiv:1204.1990v3:
  §2, p. 4, plain game, Theorem 2.1 and the paragraph on tuple starts.
- L. Libkin, *Elements of Finite Model Theory*, Texts in Theoretical Computer Science, Springer,
  2004, Chapter 11 (not read; unverified).
