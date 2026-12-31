# Sections of the limit of an inverse sequence of sheaves

On a small site $(C,J)$ let $F_n$ be sheaves of sets with maps $d_n:F_{n+1}\to F_n$ for $n\ge1$. Put

$$L(U)=\left\{(x_n)_{n\ge1}\in\prod_{n\ge1}F_n(U)\ \middle|\ (d_n)_U(x_{n+1})=x_n\text{ for all }n\ge1\right\}.$$

With coordinatewise restriction and the coordinate projections, $L$ is a limit of this sequence in sheaves of sets. No surjectivity assumption is needed.

## Depends on

- [Grothendieck topologies](../grothendieck-topologies-and-coverages/grothendieck-topology.md)
- [Unique gluing over covering sieves](../unique-gluing-over-covering-sieves/statement.md): existence glues each coordinate and uniqueness preserves the transition equations.
- [Natural transformation](../../categories-and-functors/natural-transformation.md)
- [Limit of a diagram: a cone with the universal property](../../limits-and-colimits/limits-of-diagrams/limit-of-diagram.md)

## Proof depends on

- [Limits of sets as compatible families: statement](../../examples-of-categories/the-category-of-sets/limits-of-sets-as-compatible-families/statement.md): apply to the tower of sets over each object.

## Expansion

Restriction preserves the equations by naturality of each $d_n$. Given compatible local tuples over a covering sieve, glue their $n$th coordinates in $F_n$. The image of the glued $(n+1)$st coordinate and the glued $n$th coordinate agree on that sieve, so they agree globally. This gives the unique glued tuple.

For a cone from a sheaf $H$, the component maps over $U$ give the unique map $H(U)\to L(U)$ with the prescribed coordinates. These maps commute with restriction because their coordinates do. Thus they give a unique morphism of sheaves inducing the cone.

## Sources

- The argument is derived here.
- For the general passage from a presheaf limit to a sheaf, see Mathlib, [`CategoryTheory.Sheaf.isSheaf_of_isLimit`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Sites/Limits.lean#L129-L138).
