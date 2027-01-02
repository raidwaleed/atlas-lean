# Cup product through a pairing of modules

Let $G$ be profinite and $A,B,C$ discrete $G$-modules. Choose a biadditive pairing $P:A\times B\to C$ with
$P(sa,sb)=sP(a,b)$ for $s\in G$, $a\in A$, $b\in B$. Write $h:A\otimes_{\mathbb Z}B\to C$ for the
$G$-homomorphism specified by $h(a\otimes b)=P(a,b)$.

For integers $p,q\ge 0$, the cup product through $P$ is the composite

$$
H^p(G,A)\times H^q(G,B)\xrightarrow{\ \cup\ } H^{p+q}(G,A\otimes_{\mathbb Z}B)
\xrightarrow{\ h_*\ }H^{p+q}(G,C).
$$

Here $h_*$ denotes change of coefficients in continuous cochain cohomology.

## Depends on

- [Tensor product of discrete coefficient modules](tensor-product.md)
- [Cup product on cohomology with discrete coefficients](discrete-cohomology.md)
- [Maps on cohomology induced by compatible pairs](../../discrete-coefficients/cohomology-commutes-with-direct-limits.md)

## Proof depends on

- [Cup product on continuous cohomology](continuous-cohomology.md)

## Sources

- J. S. Milne, *Class Field Theory*, version 4.03 (2020), <https://www.jmilne.org/math/CourseNotes/CFT.pdf>: Chapter II,
  equation (18) and the construction following it, p. 74, with §4, pp. 87–88, for profinite groups.
- J. S. Milne, *Arithmetic Duality Theorems*, 2nd ed., BookSurge (2006),
  <https://www.jmilne.org/math/Books/ADTnot.pdf>: Chapter I,
  §0, p. 2 and Proposition 0.14(a), pp. 9–10, for the cup pairing with discrete coefficients.
- M. F. Lim, *Poitou-Tate duality over extensions of global fields*, J. Number Theory 132 (2012), 2636–2672,
  <https://arxiv.org/abs/1104.1484v3>:
  Definition 3.3.1 and the induced pairing, pp. 19–20 (continuous cochains).
