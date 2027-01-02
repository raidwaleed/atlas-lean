# Cup product of homogeneous cochains

For a profinite group $G$ and a discrete $G$-module $M$, let $C^n(G,M)$ consist of the continuous
$G$-equivariant functions $G^{n+1}\to M$ for the diagonal left action, $n\ge 0$. Take discrete $G$-modules
$A,B$ and nonnegative integers $p,q$. The product of $f\in C^p(G,A)$ and $g\in C^q(G,B)$ is the cochain
in $C^{p+q}(G,A\otimes_{\mathbb Z}B)$ given by

$$
(f\cup g)(t_0,\ldots,t_{p+q})=f(t_0,\ldots,t_p)\otimes g(t_p,\ldots,t_{p+q}),\qquad t_i\in G.
$$

The two argument lists share $t_p$. The pairing here is $(a,b)\mapsto a\otimes b$, with diagonal action on
the target.

## Depends on

- [Tensor product of discrete coefficient modules](tensor-product.md)
- [Cohomology of a profinite group with discrete coefficients](../../discrete-coefficients/cohomology-with-discrete-coefficients.md)

## Proof depends on

- [Cup product of cochains with topological coefficients](continuous-cochains.md)

## Sources

- R. Sharifi, *Group and Galois Cohomology*, UCLA lecture notes (undated, 79-page PDF, SHA-256 prefix
  `ca2e05b5a054`), <https://www.math.ucla.edu/~sharifi/notes/groupcoh.pdf>:
  Definition 1.9.1 and Remark 1.9.3, pp. 37–38, for the tensor product in homogeneous and inhomogeneous
  coordinates.
- M. F. Lim, *Poitou-Tate duality over extensions of global fields*, J. Number Theory 132 (2012), 2636–2672,
  <https://arxiv.org/abs/1104.1484v3>:
  Definition 3.3.1, p. 19, for continuous cochains with the tensor pairing.
