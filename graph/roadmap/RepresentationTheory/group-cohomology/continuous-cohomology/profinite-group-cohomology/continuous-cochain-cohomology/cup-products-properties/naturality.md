# Naturality in the coefficient modules

Let $G$ be profinite. Suppose $u:A\to A'$ and $v:B\to B'$ are equivariant homomorphisms of discrete
$G$-modules. Use tensor products over $\mathbb Z$, and write $w_*$ for the map on cohomology induced by a
coefficient map $w$. For $x\in H^p(G,A)$, $y\in H^q(G,B)$ and integers $p,q\ge 0$, the compatibility is

$$
u_*x\cup v_*y=(u\otimes v)_*(x\cup y)\quad\text{in }H^{p+q}(G,A'\otimes B'),
$$

where $(u\otimes v)(a\otimes b)=u(a)\otimes v(b)$ for $a\in A$ and $b\in B$.

## Expansion

Supply a reference for naturality in both variables on **continuous** cohomology with arbitrary discrete
coefficients, or formalize the comparison on continuous representatives. The ordinary group theorem alone
does not identify the two classes in continuous cohomology.

## Depends on

- [Tensor product of discrete coefficient modules](tensor-product.md)
- [Cup product on cohomology with discrete coefficients](discrete-cohomology.md)
- [Maps on cohomology induced by compatible pairs](../../discrete-coefficients/cohomology-commutes-with-direct-limits.md)

## Proof depends on

- [Cup product of homogeneous cochains](homogeneous-cochains.md)

## Sources

- J. S. Milne, *Class Field Theory*, version 4.03 (2020), <https://www.jmilne.org/math/CourseNotes/CFT.pdf>: Chapter II,
  Proposition 1.38(a), p. 73 (naturality for ordinary group cohomology), and §4, pp. 87–88 (profinite
  cohomology).
- M. F. Lim, *Poitou-Tate duality over extensions of global fields*, J. Number Theory 132 (2012), 2636–2672,
  <https://arxiv.org/abs/1104.1484v3>:
  Definition 3.3.1, pp. 19–20, for the continuous product. The naturality identity for arbitrary discrete
  coefficients is derived here.
