# Quadratic systems are equivalent to homotopy left divisibility

Let $l>1$ and $m,s\ge1$ be integers. Put $V^d_r=S^d_1\vee\cdots\vee S^d_r$, the wedge of $r$ copies of the $d$-sphere, and put $Y_l=S^l$ for even $l$ and $Y_l=S^l\vee S^l$ for odd $l$. Let $a=(a_q^{i,j})$ be an integer array indexed by $1\le i<j\le s$ and $1\le q\le m$. Use the based PL maps $W$ and $W_2$ of [the construction of the Whitehead maps](whitehead-maps.md).

From $l,m,s$ and $a$ alone one can compute a based PL map $W_s(a):V^{2l-1}_m\to V^l_s$, represented by a simplicial map between subdivisions of these [finite simplicial complexes](../../../Combinatorics/polytopes-simplicial-complexes/rational-homology-of-simplicial-complexes/is-simplicial-complex.md), whose restriction to the $q$-th sphere represents

$$
\sum_{1\le i<j\le s}\iota_{i,j}\circ W_2(a_q^{i,j})\in\pi_{2l-1}(V^l_s),
$$

where $\iota_{i,j}:S^l\vee S^l\to V^l_s$ includes the first sphere as $S^l_i$ and the second as $S^l_j$. For $s=1$ the sum is empty and $W_s(a)$ is the constant map.

For every integer array $b=(b_q)$, $1\le q\le m$, let $\beta_l(b):V^{2l-1}_m\to Y_l$ restrict on the $q$-th sphere to $W(b_q)$ for even $l$ and to $W_2(b_q)$ for odd $l$. It is a based PL map, and a simplicial map between subdivisions that represents it can be computed from $l,m$ and $b$.

With this one map $W_s(a)$ the following holds for every $b$.

If $l$ is even, there are integers $x_1,\ldots,x_s$ satisfying

$$
\sum_{1\le i<j\le s}a_q^{i,j}x_ix_j=b_q
\qquad(1\le q\le m)
$$

if and only if there is a PL map $\varkappa:V^l_s\to Y_l$ such that

$$
\varkappa\circ W_s(a)\simeq\beta_l(b).
$$

If $l$ is odd and every $a_q^{i,j}$ is even, there are integers $x_1,\ldots,x_s,y_1,\ldots,y_s$ satisfying

$$
\sum_{1\le i<j\le s}a_q^{i,j}(x_iy_j-x_jy_i)=b_q
\qquad(1\le q\le m)
$$

if and only if there is such a PL map $\varkappa$. Here $\simeq$ denotes homotopy.

## Depends on

- [Finite abstract simplicial complex](../../../Combinatorics/polytopes-simplicial-complexes/rational-homology-of-simplicial-complexes/is-simplicial-complex.md)
- [Whitehead maps and their integer multiples](whitehead-maps.md)
- [Homotopy of continuous maps](../../algebraic-topology/homotopy-theory/homotopy.md)
- [Based homotopy classes of maps of spheres and homotopy groups](../../algebraic-topology/homotopy-theory/higher-homotopy-groups/homotopy-group-based-sphere-maps.md)

## Proof depends on

- [Effective degree and homotopy classification for sphere maps](sphere-degree-theorem.md)
- [Hopf–Whitehead injectivity and composition formulas](hopf-whitehead-composition-theorem.md)

## Sources

A. Skopenkov, Extendability of simplicial maps is undecidable, Discrete Comput. Geom. 69, 250–259, 2023, [published version](https://doi.org/10.1007/s00454-022-00454-0), arXiv:2008.00492v2: Section 1, Proposition 1.7 and its proof.
