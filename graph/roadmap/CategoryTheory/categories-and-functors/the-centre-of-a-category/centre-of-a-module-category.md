# The centre of a module category and the centre of the ring

Let $R$ be a ring with identity, not necessarily commutative, and let $Z(R) = \{ z \in R : zr = rz \text{ for all } r \in R \}$ be its centre. Let $R\text{-Mod}$ be the category of the left $R$-modules that lie in a fixed universe containing $R$, with the $R$-linear maps as arrows. The [centre of this category](statement.md) is the monoid of the natural transformations from the identity functor of $R\text{-Mod}$ to itself, with composition as multiplication: its elements are the families $\eta = (\eta_M)$ of $R$-linear maps $\eta_M \colon M \to M$, one for each module $M$, with $f \circ \eta_M = \eta_N \circ f$ for every $R$-linear map $f \colon M \to N$.

For $z \in Z(R)$ let $\lambda(z)$ be the family of the maps $M \to M$, $x \mapsto zx$. Then $\lambda$ is an isomorphism of monoids from $Z(R)$, with its multiplication, onto the centre of $R\text{-Mod}$. Its inverse sends $\eta$ to $\eta_R(1)$, where $R$ is regarded as a left module over itself. Moreover, $\lambda$ respects addition: $\lambda(z + z')_M = \lambda(z)_M + \lambda(z')_M$ for all $z, z' \in Z(R)$ and every module $M$.

## Expansion

Multiplication by a central element is an $R$-linear map on each module, and it commutes with all $R$-linear maps. Conversely, let $\eta$ be in the centre of the category and put $z = \eta_R(1)$. For an element $x$ of a module $M$ the map $R \to M$, $r \mapsto rx$, is $R$-linear, and naturality for this map gives $\eta_M(x) = zx$. For $M = R$ and $x = r$ this says $\eta_R(r) = zr$, while linearity of $\eta_R$ gives $\eta_R(r) = rz$. So $z$ is central and $\eta = \lambda(z)$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the book of Bass for the centre of a category and the example of modules over a ring, compare the statement with it and give the place.

## Depends on

- [The centre of a category: definition](statement.md)
- [Natural transformation](../natural-transformation.md)
- [Ring with identity](../../../Algebra/rings-and-fields/ring-with-identity.md)
- [Module over a semiring](../../../Algebra/modules/module.md)
- [Linear map](../../../Algebra/modules/linear-map.md)

## Proof depends on

None.

## Sources

- H. Bass, *Algebraic K-Theory*, W. A. Benjamin, 1968 (not read; unverified).
