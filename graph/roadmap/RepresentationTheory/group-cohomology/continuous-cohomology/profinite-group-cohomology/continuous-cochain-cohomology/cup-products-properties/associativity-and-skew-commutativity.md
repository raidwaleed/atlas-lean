# Associativity and skew commutativity

Let $G$ be profinite. For discrete $G$-modules $A,B,C$ use tensor products over $\mathbb Z$ with diagonal
action. Denote the coefficient isomorphisms by

$$
a:(A\otimes B)\otimes C\longrightarrow A\otimes(B\otimes C),\qquad
s:A\otimes B\longrightarrow B\otimes A,
$$

where $a$ changes the parentheses and $s$ exchanges the factors. Write $a_*,s_*$ for the corresponding maps
on cohomology. For nonnegative integers $p,q,r$ and $x\in H^p(G,A)$, $y\in H^q(G,B)$, $z\in H^r(G,C)$,

$$
a_*\bigl((x\cup y)\cup z\bigr)=x\cup(y\cup z),\qquad
s_*(x\cup y)=(-1)^{pq}y\cup x.
$$

## Expansion

Supply a reference for the two identities on profinite cohomology, or formalize passage from the ordinary
laws on a common finite quotient. For the signed interchange, the comparison must hold modulo continuous
coboundaries, not just modulo coboundaries of arbitrary cochains.

## Depends on

- [Tensor product of discrete coefficient modules](tensor-product.md)
- [Cup product on cohomology with discrete coefficients](discrete-cohomology.md)
- [Maps on cohomology induced by compatible pairs](../../discrete-coefficients/cohomology-commutes-with-direct-limits.md)

## Proof depends on

- [Cup product of homogeneous cochains](homogeneous-cochains.md)
- [Cohomology as a direct limit over finite quotients](../../discrete-coefficients/cohomology-as-a-direct-limit-over-finite-quotients.md)
- [Cup product laws for finite groups](../../../../cup-products/cup-products-in-tate-cohomology.md)

## Sources

- R. Sharifi, *Group and Galois Cohomology*, UCLA lecture notes (undated, 79-page PDF, SHA-256 prefix
  `ca2e05b5a054`), <https://www.math.ucla.edu/~sharifi/notes/groupcoh.pdf>:
  Corollary 1.9.7 and Proposition 1.9.8, pp. 40–41 (ordinary group laws); Proposition 2.2.16, pp. 67–68
  (finite quotients).
- J. S. Milne, *Class Field Theory*, version 4.03 (2020), <https://www.jmilne.org/math/CourseNotes/CFT.pdf>: Chapter II,
  Proposition 1.39(a)–(b), p. 73, and Proposition 4.2, p. 87. The extension of the two identities to
  continuous cohomology with discrete coefficients is derived here.
