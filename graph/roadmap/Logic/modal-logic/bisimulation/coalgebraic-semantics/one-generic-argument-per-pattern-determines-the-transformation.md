# One generic argument per pattern determines a natural transformation of GSOS type

Let $A$ be a finite set of actions, $\Sigma$ a signature with finite arities, $T$ its [term monad](term-monad-of-a-signature.md), $BX=(\mathcal P_{\mathrm{fin}}X)^A$ with the action of functions by images as on the page on [the natural transformation of a set of GSOS rules](natural-transformation-of-a-gsos-rule-set.md), and let $\rho\colon\Sigma(\mathrm{Id}\times B)\Rightarrow BT$ be a [natural transformation](../../../../CategoryTheory/categories-and-functors/natural-transformation.md). Fix an operator $\sigma$ of arity $n$.

A *shape* is a family $K=(K^a_i)$ of natural numbers, for $1\le i\le n$ and $a\in A$. Its *pattern* is the family of the sets $P_i=\{a:K^a_i\ge1\}$. Let $G_K$ be the set of the distinct variables $x_1,\dots,x_n$ and $y^a_{ij}$ for $1\le j\le K^a_i$; the variables $y^a_{ij}$ with fixed $i$ and $a$ form the *block* $(i,a)$. The *generic argument* of shape $K$ is

$$
g_K=\sigma\bigl((x_1,\beta_1),\dots,(x_n,\beta_n)\bigr)\in\Sigma(G_K\times BG_K),\qquad \beta_i(a)=\{y^a_{i1},\dots,y^a_{iK^a_i}\},
$$

and $S_K(c)=\rho_{G_K}(g_K)(c)$ for $c\in A$, a finite set of terms over $G_K$. A function $h\colon G_K\to G_L$ between shapes with the same pattern is *block-preserving* if $h(x_i)=x_i$ for all $i$ and $h$ maps each block $(i,a)$ of $G_K$ into the block $(i,a)$ of $G_L$. A block-preserving function is *block-surjective* if it maps each block $(i,a)$ of $G_K$ onto the block $(i,a)$ of $G_L$; so it fixes the $x_i$ as well.

Let $P$ be a pattern. Let $N\ge1$ be at least the numbers of item 3 of the page on [generic arguments](generic-arguments-of-a-transformation-of-gsos-type.md) for $P$ and every $c\in A$; there are finitely many, as $A$ is finite. Let $k$ be the shape with $k^a_i=N$ for $a\in P_i$ and $k^a_i=0$ otherwise. Then for every $c\in A$ and every shape $K$ with the pattern $P$

$$
S_K(c)=\{(Th)(t): t\in S_k(c),\ h\colon G_k\to G_K\text{ block-preserving}\}.
$$

If $P$ is empty, in particular if $\sigma$ has arity $0$, then $k$ and $K$ are both the shape without blocks, the only block-preserving map is the identity, and the statement holds trivially.

## Depends on

- [Generic arguments of a natural transformation of GSOS type](generic-arguments-of-a-transformation-of-gsos-type.md)

## Proof depends on

- [Generic arguments of a natural transformation of GSOS type](generic-arguments-of-a-transformation-of-gsos-type.md)

## Expansion

The statement and its proof are derived here; no further steps need pages.

## Sources

- The statement and its proof are derived here.
