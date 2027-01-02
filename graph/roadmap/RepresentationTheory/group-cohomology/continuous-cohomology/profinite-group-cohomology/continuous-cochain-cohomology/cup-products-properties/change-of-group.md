# Change of group and the projection formula

For a profinite group $G$ and a closed subgroup $H$, take discrete $G$-modules $A,B$, and put
$T=A\otimes_{\mathbb Z}B$ with the diagonal action. Let $p,q$ be nonnegative integers. Use the following
maps on continuous cochain cohomology.

**Restriction.** For $x\in H^p(G,A)$ and $y\in H^q(G,B)$, restriction to $H$ satisfies

$$
\operatorname{res}(x\cup y)=\operatorname{res}(x)\cup\operatorname{res}(y)\quad\text{in }H^{p+q}(H,T).
$$

**Inflation.** If $H$ is normal, write $M^H$ for the elements of a module $M$ fixed by $H$. For
$x\in H^p(G/H,A^H)$ and $y\in H^q(G/H,B^H)$, let $P:A^H\times B^H\to T^H$ send $(a,b)$ to $a\otimes b$.
Inflation from $G/H$ to $G$ satisfies

$$
\operatorname{inf}(x\cup_P y)=\operatorname{inf}(x)\cup\operatorname{inf}(y)\quad\text{in }H^{p+q}(G,T).
$$

**Projection formula.** If $H$ is open, let $\operatorname{cor}$ denote corestriction to $G$. For
$x\in H^p(H,A)$ and $y\in H^q(G,B)$,

$$
\operatorname{cor}(x\cup\operatorname{res}(y))=\operatorname{cor}(x)\cup y\quad\text{in }H^{p+q}(G,T).
$$

**Conjugation.** For $s\in G$, let $s_*$ be induced by $k\mapsto s^{-1}ks$ from $sHs^{-1}$ to $H$
and by the action of $s$ on coefficients. For $x\in H^p(H,A)$ and $y\in H^q(H,B)$,

$$
s_*(x\cup y)=s_*x\cup s_*y\quad\text{in }H^{p+q}(sHs^{-1},T).
$$

## Expansion

Supply a reference for the four compatibilities in the profinite setting, or formalize them. The ordinary
projection formula requires a comparison with corestriction at finite level. The definition of conjugation
on continuous cohomology does not by itself state that it respects products.

## Depends on

- [Tensor product of discrete coefficient modules](tensor-product.md)
- [Cup product on cohomology with discrete coefficients](discrete-cohomology.md)
- [Cup product through a pairing of modules](pairings.md)
- [Inflation, restriction and conjugation](../../discrete-coefficients/change-of-group/inflation-restriction-and-conjugation.md)
- [Corestriction for open subgroups](../../discrete-coefficients/change-of-group/corestriction.md)

## Proof depends on

- [Cup product of homogeneous cochains](homogeneous-cochains.md)
- [Cohomology as a direct limit over finite quotients](../../discrete-coefficients/cohomology-as-a-direct-limit-over-finite-quotients.md)
- [Inflation commutes with restriction and corestriction](../../discrete-coefficients/change-of-group/inflation-commutes-with-restriction-and-corestriction.md)
- [Cup product laws for finite groups](../../../../cup-products/cup-products-in-tate-cohomology.md)
- [Maps on cohomology induced by compatible pairs](../../discrete-coefficients/cohomology-commutes-with-direct-limits.md)

## Sources

- R. Sharifi, *Group and Galois Cohomology*, UCLA lecture notes (undated, 79-page PDF, SHA-256 prefix
  `ca2e05b5a054`), <https://www.math.ucla.edu/~sharifi/notes/groupcoh.pdf>:
  Definition 1.8.6, p. 28, and Proposition 1.8.12(a), p. 30 (maps); Proposition 1.9.10(a)–(c), pp. 41–42
  (ordinary restriction, inflation and projection formulas); Proposition 2.2.16 through the paragraph after
  Definition 2.2.17, pp. 67–68 (profinite maps).
- J. S. Milne, *Class Field Theory*, version 4.03 (2020), <https://www.jmilne.org/math/CourseNotes/CFT.pdf>: Chapter II,
  Proposition 1.39(c)–(e), pp. 73–74, and §4, pp. 87–88. The continuous identities, including compatibility
  with conjugation, are derived here.
