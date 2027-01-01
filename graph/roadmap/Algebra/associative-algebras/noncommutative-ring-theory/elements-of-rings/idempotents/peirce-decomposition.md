# The Peirce decomposition of a ring by an idempotent

Let $R$ be an associative [ring with identity](../../../../rings-and-fields/ring-with-identity.md), not necessarily commutative, let $e \in R$ be an [idempotent](../../../../../RingTheory/ideals-and-constructions/products-of-rings-and-fields/idempotents-and-decompositions/idempotent-element.md), not necessarily central, and put $f = 1 - e$. For $g, h \in \{e, f\}$ let $gRh = \{grh : r \in R\}$. The cases $e = 0$ and $e = 1$ are allowed.

With the operations of $R$, the corner $eRe$ is a ring with identity $e$, and the corner $fRf$ is a ring with identity $f$. Let $P$ be the set of the matrices

$$
\begin{pmatrix} a & b \\ c & d \end{pmatrix}, \qquad a \in eRe, \quad b \in eRf, \quad c \in fRe, \quad d \in fRf.
$$

With the usual addition and multiplication of matrices, $P$ is a ring, whose identity is the diagonal matrix with the entries $e$ and $f$, and the map

$$
R \to P, \qquad r \mapsto \begin{pmatrix} ere & erf \\ fre & frf \end{pmatrix}
$$

is an isomorphism of rings. Its inverse sends a matrix to the sum of its four entries. In particular, $R$ is the direct sum of its additive subgroups $eRe$, $eRf$, $fRe$ and $fRf$.

## Expansion

The element $f$ is idempotent, $ef = fe = 0$ and $e + f = 1$. An element $x$ lies in $gRh$ if and only if $gx = x = xh$. Hence the product of an element of $gRh$ and an element of $hRk$ lies in $gRk$, and the matrix operations are defined on $P$. From $r = (e + f) r (e + f)$ it follows that $r$ is the sum of the four entries of its matrix. Conversely, for a sum $r = a + b + c + d$ of elements of the four subgroups one gets $ere = a$, $erf = b$, $fre = c$ and $frf = d$, because $ef = fe = 0$. So the map is bijective and additive. It is multiplicative because $grsh = gr(e + f)sh = (gre)(esh) + (grf)(fsh)$ for $g, h \in \{e, f\}$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Lam's book for the Peirce decomposition of a ring with respect to an idempotent, compare the statement with it and give the place.

## Depends on

- [Ring with identity](../../../../rings-and-fields/ring-with-identity.md)
- [Idempotent element for a multiplication](../../../../../RingTheory/ideals-and-constructions/products-of-rings-and-fields/idempotents-and-decompositions/idempotent-element.md)

## Proof depends on

- [The complement of an idempotent](../../../../../RingTheory/ideals-and-constructions/products-of-rings-and-fields/idempotents-and-decompositions/complement-of-idempotent.md)

## Related topics

- [A complete family of central idempotents splits a semiring](../../../../../RingTheory/ideals-and-constructions/products-of-rings-and-fields/idempotents-and-decompositions/central-idempotents-split-a-semiring.md)
- [Membership in an idempotent corner](../../../../../RepresentationTheory/reductive-groups-over-local-fields/representations-of-p-adic-reductive-groups/membership-in-an-idempotent-corner.md)

## Sources

- B. Peirce, "Linear associative algebra", *American Journal of Mathematics* 4 (1881), 97–229 (not read; unverified).
- T. Y. Lam, *A First Course in Noncommutative Rings*, second edition, Graduate Texts in Mathematics 131, Springer, 2001 (not read; unverified).
