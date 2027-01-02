# A right Noetherian triangular matrix ring that is not left Noetherian

A [ring with identity](../../../Algebra/rings-and-fields/ring-with-identity.md) is *left Noetherian* if each of its left ideals is finitely generated as a left ideal, and *right Noetherian* if each of its right ideals is finitely generated as a right ideal. Let

$$R = \left\{ \begin{pmatrix} a & b \\ 0 & c \end{pmatrix} : a \in \mathbb{Z},\ b, c \in \mathbb{Q} \right\}$$

with the addition and the multiplication of matrices. Then $R$ is a ring with identity that is right Noetherian and not left Noetherian.

## Expansion

Let $I$ be the two-sided ideal of the matrices in $R$ with $a = c = 0$, and write $u(x)$ for its element with $b = x$. If $r \in R$ has the entries $a, b, c$, then $r\,u(x) = u(ax)$ and $u(x)\,r = u(xc)$. So the right ideals of $R$ inside $I$ correspond to the subspaces of $\mathbb{Q}$ as a vector space over $\mathbb{Q}$, and there are only two, $0$ and $I$. The ring $R/I$ is isomorphic to $\mathbb{Z} \times \mathbb{Q}$, and every ideal of this commutative ring is principal. So $I$ and $R/I$ are Noetherian as right $R$-modules, and hence so is $R$. On the other side, the left ideals of $R$ inside $I$ correspond to the subgroups of $\mathbb{Q}$. The additive group $\mathbb{Q}$ is not finitely generated, because finitely many rational numbers have a common denominator. So $I$ is a left ideal that is not finitely generated. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the book of McConnell and Robson for examples of triangular matrix rings that are Noetherian on one side only, compare the statement with it and give the place.

## Depends on

- [Ring with identity](../../../Algebra/rings-and-fields/ring-with-identity.md)

## Proof depends on

- [The submodule and quotient criterion for a Noetherian module](submodule-quotient-criterion.md), for the step from $I$ and $R/I$ to $R$; it is stated for left modules, and right modules over $R$ are left modules over the opposite ring

## Related topics

- [Noetherian ring](../noetherian-ring.md)

## Sources

- J. C. McConnell and J. C. Robson, *Noncommutative Noetherian Rings*, John Wiley & Sons, 1987 (not read; unverified).
