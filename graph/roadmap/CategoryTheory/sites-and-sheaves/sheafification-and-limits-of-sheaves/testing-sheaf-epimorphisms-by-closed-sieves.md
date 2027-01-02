# Testing sheaf epimorphisms by closed sieves

Let $(C,J)$ be a small site and $p:F\to G$ a morphism of sheaves of sets on it. Let $\Omega_J$ be the sheaf of closed sieves: its sections over $U$ are the sieves on $U$ equal to their $J$-closure, with restriction by pullback. The site and the sets of sections are taken in the same universe.

The following are equivalent:

1. $p$ is an epimorphism.
2. Precomposition with $p$ gives an injection from the sheaf morphisms $G\to\Omega_J$ to the sheaf morphisms $F\to\Omega_J$.
3. $p$ is locally surjective: for every object $U$ and every $y\in G(U)$, the sieve

    $$S_y=\{u:V\to U\mid y|_u\in p_V(F(V))\}$$

    covers $U$.

## Depends on

- [Grothendieck topologies](../grothendieck-topologies-and-coverages/grothendieck-topology.md): use pullback stability and transitivity for the closures.
- [Sieves on an object](../grothendieck-topologies-and-coverages/sieves-on-an-object/statement.md)
- [Closure of a sieve](../grothendieck-topologies-and-coverages/closure-of-a-sieve/statement.md)
- [Unique gluing over covering sieves](../unique-gluing-over-covering-sieves/statement.md): uniqueness of gluing detects equality of sections.
- [Natural transformation](../../categories-and-functors/natural-transformation.md)
- [Vertical composite of natural transformations](../../categories-and-functors/vertical-composition-natural-transformations.md)
- [Balanced categories: definition](../../categories-and-functors/isomorphisms-equivalences-and-transport/balanced-categories/statement.md): only the convention for epimorphisms, cancellation on the right in function notation. No balancedness assumption is needed.

## Proof depends on

- Mathlib, `CategoryTheory.classifier_isSheaf`: the closed sieves with pullback form a sheaf.

## Expansion

The implication from 1 to 2 is cancellation with just one target. For 2 to 3, compare the following two maps into that target:

$$y\longmapsto\overline{S_y},\qquad y\longmapsto\text{the maximal sieve on }U.$$

Naturality of $p$ makes $S_y$ a sieve, and $S_{y|_u}=u^*S_y$. Closure commutes with pullback: membership of $v$ on either side tests whether $(u\circ v)^*S_y$ covers. The closure is closed, since if $v^*\overline{S_y}$ covers, then $v^*S_y$ covers by transitivity. Conversely every sieve lies in its closure because pullback along one of its arrows is maximal. Thus both maps are natural and take values in $\Omega_J$.

They agree after $p$, since sections in the image lift along every arrow. By 2 they agree everywhere. In particular $1_U\in\overline{S_y}$, which means precisely that $S_y$ covers.

For 3 to 1, let $a,b:G\to H$ agree after $p$. For each $u\in S_y$, a lift of $y|_u$ gives $a_U(y)|_u=b_U(y)|_u$. Uniqueness of gluing in $H$ gives $a_U(y)=b_U(y)$. No compatibility of the chosen lifts is required.

## Sources

- The argument is derived here.
- Mathlib, [`CategoryTheory.classifier_isSheaf`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Sites/Closed.lean#L158-L172) for the closed-sieve sheaf, and [`CategoryTheory.Presheaf.IsLocallySurjective`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Sites/LocallySurjective.lean#L89-L92) for the sieve condition.
- For the equivalence of 1 and 3 under a sheafification hypothesis, see Mathlib, [`CategoryTheory.Sheaf.isLocallySurjective_iff_epi`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Sites/LocallySurjective.lean#L375-L384).
