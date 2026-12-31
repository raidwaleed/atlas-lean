# The additive group and the unitriangular groups over a field

Let $k$ be a field. An *algebraic group* over $k$ is a [group scheme](../../../AlgebraicGeometry/abelian-varieties/flatness-and-etaleness-criteria-steps/group-schemes-over-a-base.md) over $k$ [of finite type](../../../AlgebraicGeometry/abelian-varieties/flatness-and-etaleness-criteria-steps/is-finite-type-over-field.md). For a commutative $k$-algebra
$R$ let $G(R)$ be the group of its $R$-points. An *algebraic subgroup* of $G$ is a closed subscheme $H$ such that $H(R)$ is a subgroup of $G(R)$ for every $R$. It is
*normal* if $H(R)$ is normal in $G(R)$ for every $R$.

- The *additive group* $\mathbb G_a$ over $k$ is the affine line $\operatorname{Spec}k[x]$ with the addition of the values of $x$, so $\mathbb G_a(R)=(R,+)$.
- For $n\ge1$ the *unitriangular group* $U_n$ over $k$ is $\operatorname{Spec}k[x_{ij}:1\le i<j\le n]$, where $U_n(R)$ is the group of the upper triangular
  $n\times n$ matrices over $R$ with the entries $1$ on the diagonal, under the multiplication of matrices. The coordinate $x_{12}$ is an isomorphism from $U_2$ to
  $\mathbb G_a$.
- An algebraic group over $k$ is *unipotent* if it is isomorphic to an algebraic subgroup of $U_n$ for some $n$.

## Depends on

- [Group schemes over a base](../../../AlgebraicGeometry/abelian-varieties/flatness-and-etaleness-criteria-steps/group-schemes-over-a-base.md)
- [Finite type over a field](../../../AlgebraicGeometry/abelian-varieties/flatness-and-etaleness-criteria-steps/is-finite-type-over-field.md)

## Proof depends on

None.

## Sources

- J. S. Milne, *Algebraic Groups* (version 2.00, 20 December 2015), <https://www.jmilne.org/math/CourseNotes/iAG200.pdf>, Definition 1.1, 2.1 and 8.46 (not read; unverified): background, for the three notions.
- The definitions in this form are given here.
