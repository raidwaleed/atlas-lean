# Equivariant higher diagonals and descent of relative self-products

For each space $X$ write $C_*(X)$ for its integral singular chains.
Let $C_2=\{1,T\}$ be the group of order two. Let $W$ be the free resolution of the trivial
$\mathbb Z[C_2]$-module $\mathbb Z$ with one free generator $e_j$ in each
degree $j\ge0$, augmentation $e_0\mapsto1$ and differential

$$
\partial e_j=(1+(-1)^jT)e_{j-1}\qquad(j\ge1).
$$

There is a natural equivariant chain map over $\mathbb Z$

$$
D:W\otimes C_*(X)\longrightarrow C_*(X)\otimes C_*(X),
\qquad D_j(c)=D(e_j\otimes c).
$$

Here $T$ acts trivially on the input $C_*(X)$ and by graded interchange
$x\otimes y\mapsto(-1)^{|x||y|}y\otimes x$ on the output. The map $D_0$
is the Alexander–Whitney diagonal. On a singular $m$-simplex $\sigma$ the
terms of $D_j(\sigma)$ are tensors of faces, allowing the whole simplex.
The maps descend to normalized chains, which quotient out degenerate
simplices. They satisfy

$$
D_j(\sigma)=0\quad(j>m),\qquad
D_m(\sigma)=(-1)^m\sigma\otimes\sigma.
$$

For a CW pair $(X,A)$ put $C^p=C^p(X,A;\mathbb F_2)$, zero in negative
degrees. Use coboundary $d$ given by precomposition with $\partial$.
Evaluation of $a\otimes b$ on $D_j$ modulo two gives natural bilinear
products $\smile_j:C^p\times C^q\to C^{p+q-j}$ for $p,q,j\ge0$, with
$\smile_0$ the ordinary cup product. With $\smile_{-1}=0$ they satisfy

$$
d(a\smile_j b)=da\smile_j b+a\smile_j db+a\smile_{j-1}b+b\smile_{j-1}a.
$$

For any such diagonal, an $n$-cocycle $a$ and integers $n,i\ge0$, the rule

$$
S^i([a])=\begin{cases}
[a\smile_{n-i}a] & i\le n,\\
0 & i>n
\end{cases}
$$

defines a natural group homomorphism $H^n(X,A;\mathbb F_2)\to H^{n+i}(X,A;\mathbb F_2)$.
It is independent of the cocycle representative, with $S^0x=x$ and
$S^n x=x\smile x$ for every class $x$ of degree $n$, including $n=0$.

## Depends on

- [CW pairs](../../homotopy-theory/cw-subcomplex.md)
- [Integral singular chains](../../homology-cohomology/singular-chain-complex-functor.md) and [relative singular cohomology](../../homology-cohomology/relative-cohomology.md)
- [The Alexander–Whitney map](../../../../CategoryTheory/homological-algebra/complexes-and-homology/bar-complexes-and-homology-of-categories/alexander-whitney/alexander-whitney.md) with the tensor differential and graded signs.
- [The cup product](../../homology-cohomology/cup-product.md) and [relative cup pairing](relative-cup-pairing-mod-two.md) with both subcomplexes equal to $A$.

## Proof depends on

- [Acyclic models](../../../../CategoryTheory/homological-algebra/homotopy-and-derived-categories/acyclic-models-theorem.md): extension on free generators using the contraction of the normalized faces of a simplex to its first vertex and the induced tensor contraction.
- The simplicial face and degeneracy identities and exactness of the alternating resolution for the group of order two.

## Expansion

Separate the signed integral diagonal and its normalization from the
mod-two cochain identities. Check mixed terms and changes by a coboundary
before passing to classes.

## Sources

- [N. E. Steenrod and D. B. A. Epstein, *Cohomology Operations* (1962, Chapter I, Sections 1–2, and Chapter VII)][steenrodEpstein1962] (not read; unverified), for the square and higher cup product conventions. The diagonal construction and descent are derived here.
