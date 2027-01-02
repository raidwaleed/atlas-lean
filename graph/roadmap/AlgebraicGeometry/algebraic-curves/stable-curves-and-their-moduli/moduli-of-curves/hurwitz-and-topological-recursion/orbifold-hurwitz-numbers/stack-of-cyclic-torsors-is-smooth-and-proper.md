# The stack of cyclic torsors on twisted curves is smooth and proper

Let $r\ge1$ and $g,n\ge0$ be integers with $2g-2+n>0$. The [stack $\overline{\mathcal M}_{g,n}(B\mathbb Z_r)$ of torsors under $\mathbb Z_r$ on stable twisted curves](cyclic-torsors-on-stable-twisted-curves.md) over $\mathbb C$ is a smooth and proper Deligne–Mumford stack of pure dimension $3g-3+n$.

For $a\in\mathbb Z_r^n$ the substack $\overline{\mathcal M}_{g,n}(B\mathbb Z_r;a)$ of the torsors with the monodromy $a_i$ at the $i$-th marking is nonempty if and only if $a_1+\dots+a_n=0$ in $\mathbb Z_r$. In this case the map

$$
\pi\colon\overline{\mathcal M}_{g,n}(B\mathbb Z_r;a)\to\overline{\mathcal M}_{g,n}
$$

to the coarse pointed curve is proper and flat, and quasi-finite in the sense that its geometric fibres are finite, that is, of dimension zero. The map $\pi$ is not representable in general: the objects over a pointed curve have the automorphisms given by the action of $\mathbb Z_r$ on the torsor. Its degree as a map of stacks is $r^{2g-1}$. Over a smooth pointed curve $(C;x_1,\dots,x_n)$, the objects over $(C;x_1,\dots,x_n)$, with the isomorphisms that induce the identity of $(C;x_1,\dots,x_n)$, form a finite groupoid in which the sum of $1/|\operatorname{Aut}|$ over the isomorphism classes is $r^{2g-1}$.

## Depends on

- [Torsors under a cyclic group on stable twisted curves](cyclic-torsors-on-stable-twisted-curves.md)
- [Deligne–Mumford–Knudsen compactification $\overline{\mathcal{M}}_{g,n}$](../../stable-curves-and-deligne-mumford/deligne-mumford-stack-of-stable-curves.md)

## Proof depends on

- [Deligne–Mumford–Knudsen compactification $\overline{\mathcal{M}}_{g,n}$](../../stable-curves-and-deligne-mumford/deligne-mumford-stack-of-stable-curves.md)
- [Miracle flatness](../../../../../../RingTheory/modules/flatness-and-faithfully-flat-descent/miracle-flatness/miracle-flatness.md), for the flatness of $\pi$ on étale charts
- [Torsors under a cyclic group on stable twisted curves](cyclic-torsors-on-stable-twisted-curves.md), for the monodromy at the markings

## Expansion

First check the place and the statement in the cited article. A good expansion proves separately that the deformations of a torsor on a twisted curve are those of the twisted curve, that the stack is proper, and that the map $\pi$ is quasi-finite; the degree is then a count of homomorphisms from the fundamental group of a smooth pointed curve to $\mathbb Z_r$. It also states and links the inputs of that count: the fundamental group of a compact Riemann surface with punctures, the correspondence between finite étale covers of a punctured complex curve and finite topological covers (Riemann's existence theorem), the extension of such a cover over the punctures by normalization as a torsor on a twisted curve, and generic smoothness in characteristic zero, by which the degree can be read off at a general smooth pointed curve.

## Sources

- D. Abramovich, A. Corti, and A. Vistoli, *Twisted bundles and admissible covers*, Communications in Algebra 31 (2003), pp. 3547–3618, Theorem 3.0.2.
- The degree, the quasi-finiteness and the flatness of $\pi$ are derived here.
