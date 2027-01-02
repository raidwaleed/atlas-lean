# Residuation makes multiplication monotone and powers below the unit antitone

Let $R$ be a commutative residuated lattice, with monoid unit $1$ and residual characterized by $ca\le b$ if and only if $a\le c\to b$. Multiplication preserves order in each argument: for all $a,b,c\in R$,

$$
a\le b\quad\Longrightarrow\quad ca\le cb\quad\text{and}\quad ac\le bc.
$$

Consequently, for every $y\in R$ with $y\le1$, the powers of $y$ are antitone in the exponent:

$$
0\le j\le k\quad\Longrightarrow\quad y^k\le y^j
\qquad(j,k\in\mathbb N).
$$

Here $y^0=1$, and equality of exponents is allowed. The unit need not be the greatest element of $R$.

## Depends on

- [Simple and spineless equations over commutative residuated lattices](simple-and-spineless-equations-over.md): the lattice, monoid, and residual operations.

## Proof depends on

- [Context le iff](context-le-iff.md): with the right factor set to $1$, the residual describes the upper bounds on a product with fixed left factor. This gives the order preservation needed to compare successive powers.

## Sources

The definitions are those of [simple and spineless equations](simple-and-spineless-equations-over.md). The result is derived here.
