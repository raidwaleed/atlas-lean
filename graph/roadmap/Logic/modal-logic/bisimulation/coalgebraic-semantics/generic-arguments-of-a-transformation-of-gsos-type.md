# Generic arguments of a natural transformation of GSOS type

Let $A$ be a finite set of actions, $\Sigma$ a signature with finite arities, $T$ its [term monad](term-monad-of-a-signature.md), $BX=(\mathcal P_{\mathrm{fin}}X)^A$ with the action of functions by images as on the page on [the natural transformation of a set of GSOS rules](natural-transformation-of-a-gsos-rule-set.md), and let $\rho\colon\Sigma(\mathrm{Id}\times B)\Rightarrow BT$ be a [natural transformation](../../../../CategoryTheory/categories-and-functors/natural-transformation.md). Fix an operator $\sigma$ of arity $n$.

A *shape* is a family $K=(K^a_i)$ of natural numbers, for $1\le i\le n$ and $a\in A$. Its *pattern* is the family of the sets $P_i=\{a:K^a_i\ge1\}$. Let $G_K$ be the set of the distinct variables $x_1,\dots,x_n$ and $y^a_{ij}$ for $1\le j\le K^a_i$; the variables $y^a_{ij}$ with fixed $i$ and $a$ form the *block* $(i,a)$. The *generic argument* of shape $K$ is

$$
g_K=\sigma\bigl((x_1,\beta_1),\dots,(x_n,\beta_n)\bigr)\in\Sigma(G_K\times BG_K),\qquad \beta_i(a)=\{y^a_{i1},\dots,y^a_{iK^a_i}\},
$$

and $S_K(c)=\rho_{G_K}(g_K)(c)$ for $c\in A$, a finite set of terms over $G_K$. A function $h\colon G_K\to G_L$ between shapes with the same pattern is *block-preserving* if $h(x_i)=x_i$ for all $i$ and $h$ maps each block $(i,a)$ of $G_K$ into the block $(i,a)$ of $G_L$. A block-preserving function is *block-surjective* if it maps each block $(i,a)$ of $G_K$ onto the block $(i,a)$ of $G_L$; so it fixes the $x_i$ as well.

Then the following hold for every $c\in A$.

1. Let $X$ be a set and $\sigma((u_1,\gamma_1),\dots,(u_n,\gamma_n))\in\Sigma(X\times BX)$. Let $K^a_i=|\gamma_i(a)|$, and let $h\colon G_K\to X$ map $x_i$ to $u_i$ and each block $(i,a)$ bijectively onto $\gamma_i(a)$. Then $\rho_X\bigl(\sigma((u_1,\gamma_1),\dots,(u_n,\gamma_n))\bigr)(c)=\{(Th)(t):t\in S_K(c)\}$. So $\rho$ is determined by the sets $S_K(c)$.
2. If $h\colon G_L\to G_K$ is block-surjective, then $\{(Th)(t):t\in S_L(c)\}=S_K(c)$.
3. For every pattern $P$ there is a number $N$ such that, for every shape $K$ with the pattern $P$, every term in $S_K(c)$ has at most $N$ occurrences of variables. One can take for $N$ the greatest number of occurrences of variables in a term of $S_{K_P}(c)$, or $0$ if this set is empty, where $K_P$ is the shape with the pattern $P$ and blocks of size at most $1$.

## Depends on

- [Natural transformation](../../../../CategoryTheory/categories-and-functors/natural-transformation.md)
- [Term monad of a signature](term-monad-of-a-signature.md)
- [The natural transformation of an image-finite set of GSOS rules](natural-transformation-of-a-gsos-rule-set.md), for the functor $B$

## Proof depends on

None.

## Expansion

The statement and its proof are derived here; no further steps need pages.

## Sources

- The statement and its proof are derived here.
