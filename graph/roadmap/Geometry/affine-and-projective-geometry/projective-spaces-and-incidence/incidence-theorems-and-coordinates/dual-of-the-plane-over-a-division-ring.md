# The dual of the projective plane over a division ring is the plane over the opposite ring

Let $D$ be a division ring and $D^{\mathrm{op}}$ the opposite division ring, with the same elements and addition and with the product $a * b = ba$. Let $\mathbb{P}(D^3)$ be the projective plane of the three-dimensional left $D$-vector space $D^3$, that is, its [projective space](../projective-space-of-a-vector-space.md), and $\mathbb{P}((D^{\mathrm{op}})^3)$ the projective plane of the three-dimensional left $D^{\mathrm{op}}$-vector space $(D^{\mathrm{op}})^3$. For $a = (a_1, a_2, a_3) \ne 0$, the point of $\mathbb{P}((D^{\mathrm{op}})^3)$ that is spanned by $a$ consists of the triples $(a_1\lambda, a_2\lambda, a_3\lambda)$ with $\lambda \in D$, where the products are those of $D$.

Then the [dual plane](../principle-of-projective-duality.md) of $\mathbb{P}(D^3)$, whose points are the lines of $\mathbb{P}(D^3)$ and whose lines are the points of $\mathbb{P}(D^3)$, is isomorphic to $\mathbb{P}((D^{\mathrm{op}})^3)$. An isomorphism sends the point spanned by $a$ to the line

$$\ell_a = \{ Dx : x \in D^3 \setminus \{0\}, \; x_1 a_1 + x_2 a_2 + x_3 a_3 = 0 \}$$

of $\mathbb{P}(D^3)$.

## Remarks

The page on [hyperplanes as points of the dual projective space](hyperplanes-as-points-of-the-dual-projective-space.md) states the bijection between points and hyperplanes for vector spaces of any finite dimension at least one over a commutative field, for which the opposite ring is the field itself.

## Expansion

The left-linear maps $D^3 \to D$ are the maps $x \mapsto x_1a_1 + x_2a_2 + x_3a_3$. The kernel of a nonzero one is a plane of $D^3$ through the origin, every such plane is a kernel, and two of the maps have the same kernel exactly when their triples $a$ differ by a nonzero factor on the right. For a fixed $x \ne 0$ the same equation, read as an equation for $a$, describes a line of $\mathbb{P}((D^{\mathrm{op}})^3)$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Artin's book for the dual of the projective plane over a division ring, compare the statement with it and give the place.

## Depends on

- [Projective space of a vector space over a division ring](../projective-space-of-a-vector-space.md)
- [Principle of projective duality](../principle-of-projective-duality.md)

## Proof depends on

None.

## Sources

- E. Artin, *Geometric Algebra*, Interscience, 1957 (not read; unverified).
