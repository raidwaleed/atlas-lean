# Cup product on cohomology with discrete coefficients

Let $G$ be a profinite group. For discrete $G$-modules $A,B$, write $H^n(G,-)$ for cohomology computed
with continuous cochains. In degrees $p,q\ge 0$ the cup product with tensor coefficients is the biadditive map

$$
H^p(G,A)\times H^q(G,B)\longrightarrow H^{p+q}(G,A\otimes_{\mathbb Z}B),
\qquad (x,y)\longmapsto [f\cup g],
$$

where $f$ represents $x$, $g$ represents $y$, and the product on the right uses the
[homogeneous formula](homogeneous-cochains.md). The coefficient action on the target is diagonal.

## Depends on

- [Cohomology of a profinite group with discrete coefficients](../../discrete-coefficients/cohomology-with-discrete-coefficients.md)
- [Tensor product of discrete coefficient modules](tensor-product.md)
- [Cup product of homogeneous cochains](homogeneous-cochains.md)

## Proof depends on

- [Cup products of cocycles and coboundaries](cocycles-and-coboundaries.md)
- [Cup product on continuous cohomology](continuous-cohomology.md)

## Sources

- J. S. Milne, *Class Field Theory*, version 4.03 (2020), <https://www.jmilne.org/math/CourseNotes/CFT.pdf>: Chapter II,
  Proposition 1.38 and its proof, p. 73, and §4, pp. 87–88, especially the paragraph after Corollary 4.3 on
  profinite groups.
- M. F. Lim, *Poitou-Tate duality over extensions of global fields*, J. Number Theory 132 (2012), 2636–2672,
  <https://arxiv.org/abs/1104.1484v3>:
  Definition 3.3.1 and the induced cohomology pairing, pp. 19–20, with discrete coefficients and
  $(a,b)\mapsto a\otimes b$.
