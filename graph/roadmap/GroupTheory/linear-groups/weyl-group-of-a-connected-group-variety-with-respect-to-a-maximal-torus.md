# Weyl group of a connected group variety with respect to a maximal torus

Let $k$ be a field, $G$ a connected group variety over $k$, affine or not, and $T$ a [maximal torus](cartan-subgroup-of-a-connected-group-variety.md) in $G$. The *Weyl group* of $G$ with respect to $T$ is the quotient

$$
W(G, T) = N_G(T) / C_G(T)
$$

of the normalizer of $T$ in $G$ by the centralizer of $T$ in $G$. The quotient exists as an algebraic group over $k$, because every algebraic group over $k$ has a quotient by each of its normal algebraic subgroups. If $G$ is affine, its closed subgroup $N_G(T)$ is affine too, and the quotient theorem for affine algebraic groups gives $W(G, T)$ as an affine algebraic group. If $G$ is not affine, the normalizer need not be affine: in an elliptic curve the trivial torus is maximal, and its normalizer is the whole curve.

## Depends on

- [Cartan subgroup of a connected group variety](cartan-subgroup-of-a-connected-group-variety.md)

## Proof depends on

None.

## Expansion

- Define algebraic groups over a field (Milne, *Algebraic Groups*, v2.00, Definition 1.1).
- Define group varieties (Milne, *Algebraic Groups*, v2.00, §1.b, p. 23).
- Define the centralizer $C_G(H)$ of an algebraic subgroup $H$ of $G$ (Milne, *Algebraic Groups*, v2.00, 1.67).
- Define the normalizer $N_G(H)$ of an algebraic subgroup $H$ of $G$ (Milne, *Algebraic Groups*, v2.00, 1.59).
- Prove that $N_G(T)$ is closed in $G$, and therefore an affine algebraic group if $G$ is affine (Milne, *Algebraic Groups*, v2.00, Proposition 1.27 and Corollary 1.29).
- Prove that $C_G(T)$ is a normal algebraic subgroup of $N_G(T)$ (used without proof in Milne, *Algebraic Groups*, v2.00, Definition 18.58).
- Define the quotient of an affine algebraic group by a normal algebraic subgroup (Milne, *Algebraic Groups*, v2.00, Theorem 5.21).
- Define the quotient of an arbitrary algebraic group by a normal algebraic subgroup, which is needed if $G$ is not affine (Milne, *Algebraic Groups*, v2.00, Theorem 6.17 and Proposition 7.38). For smooth groups it is on [Quotient of a group variety by a closed normal subgroup scheme](../../AlgebraicGeometry/abelian-varieties/rigidity-line-bundles-and-duality/quotient-of-a-group-variety-by-a-normal-subgroup-scheme.md).

## Sources

- J. S. Milne, *Algebraic Groups* (version 2.00, 20 December 2015), <https://www.jmilne.org/math/CourseNotes/iAG200.pdf>: Proposition 1.27; Corollary 1.29; 1.59; 1.67; Theorem 5.21; Theorem 6.17; Proposition 7.38; Definition 18.58, for $k$ algebraically closed and $G$ affine. The subgroups (1.59, 1.67) and the quotient (6.17, 7.38) exist over every field $k$, whether $G$ is affine or not.
