# Vector extensions from one torsion level

Let $p$ be prime, $R$ a commutative ring with $p^a R=0$ for some $a\ge1$, and $X$ a $p$-divisible group over $R$, regarded as an abelian fppf sheaf. Put $G=X[p^a]$. For every finite projective $R$-module $W$, pushout of

$$0\to G\to X\xrightarrow{p^a} X\to0$$

along $u:G\to V(W)$ gives a natural bijection from $\operatorname{Hom}(G,V(W))$ to isomorphism classes of extensions of $X$ by $V(W)$ in abelian fppf sheaves. Isomorphisms fix both ends. Naturality in $W$ uses linear maps on the coefficients.

## Depends on

- [p-divisible group](p-divisible-group.md), including height and Serre duality
- [The fppf topology on schemes](../../grothendieck-topologies/zariski-flat-and-quasi-compact-topologies/fppf-topology-on-schemes.md)
- [Projectivity via the canonical free cover](../../../Algebra/modules/finite-presentations-of-modules/projective-modules-and-the-canonical-free-cover.md)
- For a finite projective $R$-module $W$, the vector group $V(W)$ has points $W\otimes_R S$ on an affine test $\operatorname{Spec} S$.

## Proof depends on

- [Finite levels and torsion points](../../group-schemes/p-divisible-groups/finite-to-torsion-bijective.md), for the kernel at a fixed level; the division maps in the tower are fppf epimorphisms.
- In abelian sheaves the pushout along $u$ is the quotient of $V(W)\oplus X$ by the image of $g\mapsto(-u(g),g)$, with the map to $X$ induced by multiplication by $p^a$ on the second summand.

## Expansion

Check the variance of the extension in the application. For any extension multiply a local lift of a section of $X$ by $p^a$. This removes the ambiguity in $V(W)$ and gives a canonical map out of $X$. Restrict to $G$ to recover $u$. Verify both composites using the quotient presentation; do not require surjectivity on ordinary points.

## Sources

- C.-L. Chai and F. Oort, *Moduli of abelian varieties and p-divisible groups: Density of Hecke orbits, and a conjecture by Grothendieck*, arXiv:math/0701479, for the Hodge sequence problem. The argument here concerns ordinary fppf sheaves, not crystalline Ext.
