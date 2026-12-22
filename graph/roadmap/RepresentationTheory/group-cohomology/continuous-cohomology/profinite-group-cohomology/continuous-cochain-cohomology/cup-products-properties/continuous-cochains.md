# Cup product of cochains with topological coefficients

Let $G$ be profinite. Let $A,B,C$ be Hausdorff abelian topological groups with continuous $G$-actions by
automorphisms, and let $P:A\times B\to C$ be continuous, additive in each variable and equivariant:
$P(sa,sb)=sP(a,b)$ for $s\in G$, $a\in A$, $b\in B$.

Use continuous inhomogeneous cochains $C^n_{\mathrm{cts}}(G,M)$, the continuous functions $G^n\to M$ for
$n\ge 0$ and $M=A,B,C$. For $u\in C^p_{\mathrm{cts}}(G,A)$ and $v\in C^q_{\mathrm{cts}}(G,B)$, $p,q\ge 0$, their
product is the continuous $(p+q)$-cochain with values in $C$ given by

$$
(u\cup_P v)(s_1,\ldots,s_{p+q})=
P\bigl(u(s_1,\ldots,s_p),(s_1\cdots s_p)v(s_{p+1},\ldots,s_{p+q})\bigr).
$$

Here the $s_i$ belong to $G$, the empty product is $1$, and a $0$-cochain is a single value. In homogeneous
coordinates a cochain $u$ is written as a continuous equivariant function $f:G^{p+1}\to A$ for simultaneous
left translation. The coordinate convention is $u(s_1,\ldots,s_p)=f(t_0,\ldots,t_p)$ with $t_0=1$ and
$t_i=s_1\cdots s_i$ for $1\le i\le p$. On arbitrary tuples in $G^{p+q+1}$ the biadditive product of $f$ and
the homogeneous representative $g$ of $v$ reads

$$
(f\cup_P g)(t_0,\ldots,t_{p+q})=P\bigl(f(t_0,\ldots,t_p),g(t_p,\ldots,t_{p+q})\bigr),\qquad t_i\in G.
$$

## Depends on

- [Continuous cohomology](../continuous-cohomology.md)

## Proof depends on

- [Continuous cohomology](../continuous-cohomology.md)

## Sources

- M. F. Lim, *Poitou-Tate duality over extensions of global fields*, J. Number Theory 132 (2012), 2636–2672,
  <https://arxiv.org/abs/1104.1484v3>:
  §3.3, Definition 3.3.1, p. 19, for the inhomogeneous product, here with a biadditive pairing.
- R. Sharifi, *Group and Galois Cohomology*, UCLA lecture notes (undated, 79-page PDF, SHA-256 prefix
  `ca2e05b5a054`), <https://www.math.ucla.edu/~sharifi/notes/groupcoh.pdf>:
  Theorem 1.3.3, p. 13 (change of coordinates), Definition 1.9.1 and Remark 1.9.3, pp. 37–38 (the two
  formulas for the tensor pairing).
