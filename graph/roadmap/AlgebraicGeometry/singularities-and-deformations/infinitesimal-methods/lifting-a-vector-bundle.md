# Lifting a vector bundle over a square-zero thickening

Let $X'$ be a separated scheme and let $X \to X'$ be a [closed immersion](../../schemes-and-morphisms/immersions-proper-and-quasi-finite-morphisms/closed-and-open-immersions/closed-immersion-of-schemes.md) whose ideal sheaf $I \subseteq \mathcal O_{X'}$ satisfies $I^2 = 0$. So $X$ and $X'$ have the same underlying topological space, and $I$ is a quasi-coherent $\mathcal O_X$-module. Let $E$ be a locally free $\mathcal O_X$-module of finite rank and put $\mathcal G = I \otimes_{\mathcal O_X} \mathcal End_{\mathcal O_X}(E)$.

A lift of $E$ over an open subset $U$ is a pair $(F, \rho)$ of a locally free $\mathcal O_{X'}|_U$-module $F$ of finite rank and an isomorphism $\rho \colon F / IF \to E|_U$. An isomorphism of lifts is an isomorphism of modules that is compatible with the maps $\rho$.

Choose an open covering $(U_a)$ of $X'$ by affine open subsets over which $E$ is free, a lift $(F_a, \rho_a)$ over each $U_a$, and isomorphisms of lifts $\varphi_{ab} \colon F_a \to F_b$ over $U_a \cap U_b$. Such choices exist. Over $U_a \cap U_b \cap U_c$ the endomorphism

$$
c_{abc} = \varphi_{ac}^{-1} \circ \varphi_{bc} \circ \varphi_{ab} - \operatorname{id}
$$

of $F_a$ has its image in $I F_a \cong I \otimes E$ and is a section of $\mathcal G$. Then the following holds.

1. The family $(c_{abc})$ is a Čech cocycle, and its class $o(E) \in H^2(X, \mathcal G)$ does not depend on the choices.
2. There is a lift of $E$ over the whole space if and only if $o(E) = 0$.
3. If there is one, then $H^1(X, \mathcal G)$ acts simply transitively on the set of isomorphism classes of lifts of $E$ over the whole space.
4. The group of automorphisms of each such lift is isomorphic to $H^0(X, \mathcal G)$.

## Expansion

Over an affine open subset on which $E$ is free there is a lift, and two lifts are isomorphic, since a homomorphism between free modules over a ring can be lifted from the quotient by a nilpotent ideal, and a lift of an isomorphism is an isomorphism. The automorphisms of a lift are the maps $\operatorname{id} + b$ with $b$ a section of $\mathcal G$, and they compose by addition of the $b$, because $I^2 = 0$. The two ways to compose three of the $\varphi_{ab}$ over a fourfold intersection give the cocycle condition. Another choice of the $\varphi_{ab}$ changes $(c_{abc})$ by a coboundary. If the class is zero, the $\varphi_{ab}$ can be chosen with $c_{abc} = 0$, and then they glue the $F_a$ to a lift. The Čech groups of this covering are the cohomology groups, because $\mathcal G$ is quasi-coherent and the finite intersections of the $U_a$ are affine. The last two assertions follow in the same way from the description of the automorphisms. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Hartshorne's book on deformation theory for the obstruction to the extension of a vector bundle over a thickening, compare the statement with it and give the place.

## Depends on

- [Closed immersion of schemes](../../schemes-and-morphisms/immersions-proper-and-quasi-finite-morphisms/closed-and-open-immersions/closed-immersion-of-schemes.md)
- [The Čech complex of a presheaf](../../../CategoryTheory/sites-and-sheaves/sheaf-cohomology-hypercovers-and-torsors/cech-complex-of-a-presheaf.md)
- [Cohomology of an abelian sheaf](../../../CategoryTheory/sites-and-sheaves/sheaf-cohomology-hypercovers-and-torsors/cohomology-of-an-abelian-sheaf/statement.md)

## Proof depends on

- [Čech comparison for an acyclic covering](../../../CategoryTheory/sites-and-sheaves/sheaf-cohomology-hypercovers-and-torsors/cech-comparison-for-acyclic-coverings.md)

## Sources

- R. Hartshorne, *Deformation Theory*, Graduate Texts in Mathematics 257, Springer, 2010 (not read; unverified).
