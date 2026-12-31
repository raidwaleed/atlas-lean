# Tangent exactness for a vector extension

Let $R$ be a commutative ring, $W$ finite projective and $0\to V(W)\to E\to X\to0$ exact in abelian fppf sheaves over $R$. Write $T(F)=\ker(F(R[\varepsilon]/(\varepsilon^2))\to F(R))$. Then there is a natural short exact sequence

$$0\to W\to T(E)\to T(X)\to0$$

of abelian groups, with the first map induced by $w\mapsto\varepsilon w$. The maps commute with scaling $\varepsilon$ by elements of $R$. In particular this is a sequence of modules when the tangent groups carry their usual module structures from these scalings.

## Depends on

- [The fppf topology on schemes](../../grothendieck-topologies/zariski-flat-and-quasi-compact-topologies/fppf-topology-on-schemes.md)
- [Projectivity via the canonical free cover](../../../Algebra/modules/finite-presentations-of-modules/projective-modules-and-the-canonical-free-cover.md)
- For a finite projective $R$-module $W$, the vector group $V(W)$ has points $W\otimes_R S$ on an affine test $\operatorname{Spec} S$.
- [Tangent functor](../../group-schemes/p-divisible-groups/pdivisible-lie-models/tangent-functor.md), for the square-zero test in the application.

## Proof depends on

- [Flat morphisms locally of finite presentation are universally open](../../schemes-and-morphisms/flat-morphisms-and-descent/universal-openness-of-flat-morphisms-locally-of-finite-presentation.md), to reduce an fppf cover of an affine to finitely many affine members after refinement.
- [Finitely many local witnesses generate the unit ideal](../../../RingTheory/commutative-rings/exists-finite-span-range-eq-top-of-foral.md), applied to basic opens lying in the open images of affine members.
- [Flatness of a direct sum](../../../RingTheory/modules/flatness-and-faithfully-flat-descent/flat-modules-and-exact-tensor-products/flatness-of-a-direct-sum.md), for the underlying module of a finite product of flat algebras.
- [Faithfully flat ring maps](../../../RingTheory/modules/flatness-and-faithfully-flat-descent/faithfully-flat-ring-maps/faithfully-flat-ring-maps.md), to test the finite product over maximal ideals.
- [Exactness of the extended Amitsur complex for faithfully flat ring maps](../../algebraic-stacks/flat-descent/amitsur-complex-exactness-faithfully-flat.md), in degree one for module coefficients.

## Expansion

Check the vector group convention. Local lifts on an affine cover in the fppf topology differ by a cocycle for the vector group. Kill it by a coboundary and glue. For a tangent point, subtract the constant lift of the reduction of the resulting section. Identify the remaining kernel directly on dual numbers.

## Sources

- C.-L. Chai and F. Oort, *Moduli of abelian varieties and p-divisible groups: Density of Hecke orbits, and a conjecture by Grothendieck*, arXiv:math/0701479, for the Hodge sequence problem. The argument here concerns ordinary fppf sheaves, not crystalline Ext.
