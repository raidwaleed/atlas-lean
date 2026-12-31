# Closed embeddings of affine algebraic groups over a field in general linear groups

Let $k$ be a field and let $G$ be an affine group scheme of finite type over $k$. It is not assumed that $G$ is smooth or connected, or that $k$ is perfect. For an integer $n \ge 1$ let $\mathrm{GL}_{n,k}$ be the group scheme over $k$ whose points in a commutative $k$-algebra $R$ are the invertible $n \times n$ matrices with entries in $R$.

Then there are an integer $n \ge 1$ and a homomorphism $G \to \mathrm{GL}_{n,k}$ of group schemes over $k$ that is a closed immersion. So $G$ is isomorphic to a closed subgroup scheme of $\mathrm{GL}_{n,k}$.

## Expansion

Let $A$ be the Hopf algebra of the regular functions on $G$, with comultiplication $\Delta$ and counit $\varepsilon$. Every element of $A$ lies in a finite-dimensional subspace $V$ of $A$ with $\Delta(V) \subseteq V \otimes A$; if $\Delta(a) = \sum_i u_i \otimes b_i$ with linearly independent $b_i$, then, by the coassociativity of $\Delta$ and by the counit, the span of the $u_i$ is such a subspace and contains $a$. Since $A$ is a finitely generated algebra, there is one such $V$ that contains $1$ and a finite set of generators of $A$. Let $v_1, \dots, v_n$ be a basis of $V$ and write $\Delta(v_j) = \sum_i v_i \otimes a_{ij}$ with $a_{ij} \in A$. The matrix $(a_{ij})$ defines a homomorphism $G \to \mathrm{GL}_{n,k}$. The counit gives $v_j = \sum_i \varepsilon(v_i) a_{ij}$, so the $a_{ij}$ generate $A$ as an algebra, and the map from the coordinate ring of $\mathrm{GL}_{n,k}$ to $A$ is surjective. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Waterhouse's book for the embedding of affine group schemes of finite type in general linear groups, compare the statement with it and give the place.

## Depends on

- [Group schemes over a base](../../../abelian-varieties/flatness-and-etaleness-criteria-steps/group-schemes-over-a-base.md)
- [Is Finite Type Over Field](../../../abelian-varieties/flatness-and-etaleness-criteria-steps/is-finite-type-over-field.md)
- [Scheme](../../native-general-linear-scheme-coordinates/scheme.md), for the general linear group scheme
- [Closed immersion of schemes](../../../schemes-and-morphisms/immersions-proper-and-quasi-finite-morphisms/closed-and-open-immersions/closed-immersion-of-schemes.md)

## Proof depends on

- [Spectra of commutative Hopf algebras](../../../schemes-and-morphisms/group-schemes-and-hopf-algebras/affine-group-schemes-and-hopf-algebras/spec-of-commutative-hopf-algebras.md)

## Sources

- W. C. Waterhouse, *Introduction to Affine Group Schemes*, Graduate Texts in Mathematics 66, Springer, 1979 (not read; unverified).
