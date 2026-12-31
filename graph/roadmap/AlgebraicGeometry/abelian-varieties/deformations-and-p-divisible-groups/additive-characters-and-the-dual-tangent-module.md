# Additive characters and the dual tangent module

Let $X$ be a $p$-divisible group over a commutative ring $R$ with $p^aR=0$, $a\ge1$, and put $G=X[p^a]$. For each finite projective $R$-module $W$ there are natural isomorphisms

$$\operatorname{Hom}(G,V(W))\simeq \operatorname{Lie}(X^t/R)\otimes_R W
\simeq \operatorname{Hom}_R(\operatorname{Lie}(X^t/R)^\vee,W).$$

The first Hom is in abelian fppf sheaves, with scalars acting through the vector group. For $W=R$ the tangent character associated to $f:G\to\mathbb G_a$ is $1+\varepsilon f$ over $R[\varepsilon]/(\varepsilon^2)$.

## Depends on

- [p-divisible group](p-divisible-group.md), including height and Serre duality
- [The fppf topology on schemes](../../grothendieck-topologies/zariski-flat-and-quasi-compact-topologies/fppf-topology-on-schemes.md)
- [Projectivity via the canonical free cover](../../../Algebra/modules/finite-presentations-of-modules/projective-modules-and-the-canonical-free-cover.md)
- For a finite projective $R$-module $W$, the vector group $V(W)$ has points $W\otimes_R S$ on an affine test $\operatorname{Spec} S$.
- [Tangent functor](../../group-schemes/p-divisible-groups/pdivisible-lie-models/tangent-functor.md), evaluated on the dual numbers.
- [Lie module](../../group-schemes/p-divisible-groups/pdivisible-lie-models/lie.md), the linear dual of the cotangent module.

## Proof depends on

- [Finite locally free group schemes and Cartier duality](finite-locally-free-group-schemes-and-cartier-duality.md), item 2, for characters into the multiplicative group.
- [The Cartier dual of a p-divisible group](../../group-schemes/p-divisible-groups/geometric-cartier-dual-tower.md), for the identification of $G^D$ with $X^t[p^a]$.
- [Representability of the formal tangent functor of a p-divisible group](../../group-schemes/p-divisible-groups/formal-lie-model.md), since a ring killed by $p^a$ is $p$-adically complete.
- [Lifting through a surjection for a projective module](../../../Algebra/modules/finite-presentations-of-modules/projective-lifting.md), to exhibit a finite projective module as a retract of a finite free one.
- [Finite projective Hom and tensor](../../../Algebra/categories-of-algebraic-structures/modules/finite-projective-tensor-hom/finite-projective-hom-tensor-bijective.md), for the tensor comparison with the linear dual.

## Expansion

Check the tangent and dual conventions against the source. A character reducing to one has unique coefficient of $\varepsilon$ in the coordinate algebra of $G$; multiplication of characters adds coefficients. The whole tangent module of $X^t$ is killed by $p^a$. Use finite free coefficients first and then restrict along a splitting. Verify the last map sends $v\otimes w$ to $\lambda\mapsto\lambda(v)w$.

## Sources

- C.-L. Chai and F. Oort, *Moduli of abelian varieties and p-divisible groups: Density of Hecke orbits, and a conjecture by Grothendieck*, arXiv:math/0701479, for the Hodge sequence problem. The argument here concerns ordinary fppf sheaves, not crystalline Ext.
