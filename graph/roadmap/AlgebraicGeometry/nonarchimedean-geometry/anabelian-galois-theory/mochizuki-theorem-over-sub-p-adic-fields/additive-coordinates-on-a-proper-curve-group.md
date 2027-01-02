# Additive coordinates on a proper curve group

Let $Y$ be a smooth proper connected curve of genus $g$ over an algebraically closed field of characteristic zero. Fix a prime $p$ and let $D$ be the maximal pro-$p$ quotient of its étale fundamental group. Choose the images $s_1,\ldots,s_{2g}$ in $D$ of the generators in a surface presentation of the fundamental group by profinite completion.

For every Hausdorff topological $\mathbb Z_p$-module $W$ (addition and scalar multiplication continuous), evaluation is an isomorphism of $\mathbb Z_p$-modules

$$\operatorname{Hom}_{\mathrm{cont}}(D,W)\longrightarrow W^{2g},\qquad h\longmapsto(h(s_i))_{i=1}^{2g},$$

where homomorphisms take values in the additive group.

## Depends on

- [Étale fundamental group of a curve over an algebraically closed field of characteristic zero](fundamental-group-of-a-curve-in-characteristic-zero.md): take $r=0$.
- [Geometrically pro-$p$ étale fundamental group](geometrically-pro-p-fundamental-group.md)
- [Pro-$p$ group](../../../../GroupTheory/profinite-and-topological-groups/free-pro-p-groups/is-pro-p.md)
- [The ring of p-adic integers](../../../../NumberTheory/p-adic-numbers/p-adic-integers-perfections-and-tilts/p-adic-integers.md)
- [Kernel of a homomorphism from a group](../../../../GroupTheory/group-basics/group-homomorphism-kernel.md)
- [Abelian group](../../../../GroupTheory/group-basics/abelian-group.md)
- [Topological group](../../../../Topology/topological-groups/topological-group.md)
- [Hausdorff space](../../../../Topology/general-topology/hausdorff-separation/hausdorff-space.md)
- [Profinite completion](../../../../GroupTheory/profinite-and-topological-groups/profinite-rigidity/profinite-completion.md)

## Proof depends on

- [Abelianization of the orientable surface presentation](../../../../GroupTheory/presentations-and-decision-problems/finite-generation-and-presentation/generators-relations-and-presentations-of-groups/finitely-presented-groups/one-relator-groups/orientable-ab.md)
- [Homomorphisms out of a presented group (von Dyck's theorem)](../../../../GroupTheory/presentations-and-decision-problems/finite-generation-and-presentation/generators-and-relations/universal-property-of-presented-groups.md)
- [The kernel of a homomorphism from a group is a normal subgroup](../../../../GroupTheory/group-basics/homomorphisms-and-isomorphism-theorems/kernel-is-normal.md)
- [First isomorphism theorem for groups](../../../../GroupTheory/group-basics/first-isomorphism-groups.md): a map to a finite group has a finite quotient by its kernel.
- [Open profinite completion of a group](../../../../Topology/topological-groups/profinite-completion-of-topological-groups/completion.md): use the discrete topology on the surface group.
- [Coordinates of the canonical map](../../../../Topology/topological-groups/profinite-completion-of-topological-groups/eta-fn-apply.md)
- [Density of the canonical homomorphism](../../../../Topology/topological-groups/profinite-completion-of-topological-groups/dense-range-eta.md)
- [Continuous maps into a Hausdorff space that agree on a dense set are equal](../../../../Topology/general-topology/hausdorff-separation/continuous-maps-agree-on-dense.md)
- [The field of p-adic numbers](../../../../NumberTheory/p-adic-numbers/p-adic-valuations-norms-and-completion/p-adic-numbers.md)
- [The rational-valued absolute value on the completed field](../../../../NumberTheory/p-adic-numbers/p-adic-valuations-norms-and-completion/the-p-adic-norm-and-the-field-of-p-adic-numbers/the-rational-valued-absolute-value-on-the-comple.md)
- [Reduction of a p-adic integer modulo a prime power](../../../../NumberTheory/p-adic-numbers/p-adic-integers-perfections-and-tilts/the-p-adic-integers-and-their-residue-rings/reduction-of-a-p-adic-integer-modulo-a-prime-pow.md)
- [Kernel of reduction of p-adic integers modulo a prime power](../../../../RingTheory/valuation-rings/henselian-local-ring-criteria/kernel-of-prime-power-reduction.md)
- [Limits of sets as compatible families: statement](../../../../CategoryTheory/examples-of-categories/the-category-of-sets/limits-of-sets-as-compatible-families/statement.md)
- [Sum over a finite set](../../../../Algebra/big-operators/sums-and-products-over-finite-sets/sum.md)

## Expansion

Let $\Gamma$ be the discrete group on the indicated generators with the product of the $g$ commutators as its one relation. Its image in $D$ is dense, being the image of a dense subgroup of its profinite completion under the continuous quotient map. Thus the values on the generators determine a continuous homomorphism to $W$.

For each $i$ and $m\ge1$, send the $i$th generator to $1$ and the others to $0$ in $\mathbb Z/p^m\mathbb Z$. The relation vanishes. The map extends continuously to the profinite completion by projection to the quotient by its kernel, then factors through $D$ since the target is a finite $p$-group. These maps agree under reduction by density.

They give a continuous additive character $\lambda_i:D\to\mathbb Z_p$. Indeed, compatible residues determine a unique $p$-adic integer: the integer representatives form a Cauchy sequence, and the resulting element has each prescribed residue since the differences from the $m$th representative have absolute value at most $p^{-m}$ from that point on. Two such elements differ by an element of $p^m\mathbb Z_p$ for every $m$, hence are equal. Addition can be checked on residues, and the residue classes give a neighbourhood basis, so continuity follows from the finite levels.

The inverse to evaluation sends $(w_i)$ to $\delta\mapsto\sum_i\lambda_i(\delta)w_i$. This map is continuous by the module operations, and the formula is linear in the tuple. For $g=0$ the tuple is empty and the sum is zero.

## Sources

- The argument is derived here.
