# Steady states in the relative interiors of faces of invariant polyhedra

Let a chemical reaction network have a finite set $S$ of species and finitely many reactions $y_r \to y'_r$ between complexes $y_r, y'_r \in \mathbb{N}^S$, and let $k_r > 0$ be rate constants for which the mass-action system

$$
\dot c = \sum_r k_r\, c^{y_r} (y'_r - y_r), \qquad c^y = \prod_{s \in S} c_s^{y_s}, \quad 0^0 = 1,
$$

is complex balanced: there is a point $c^* \in \mathbb{R}^S$ with all coordinates positive that is [complex balanced](../../../reaction-network-structure/complex-balancing-and-the-deficiency-zero-theore/is-complex-balanced.md), that is, at every complex the total rate of the reactions that consume it equals the total rate of the reactions that produce it.

Let $c^{(0)} \in \mathbb{R}^S$ have all coordinates positive, let $H$ be the span of the reaction vectors $y'_r - y_r$, and for $Z \subseteq S$ let

$$
F_Z = \{c \in c^{(0)} + H : c \ge 0,\ c_i = 0 \text{ for all } i \in Z\} .
$$

Suppose that $Z$ is nonempty, that $F_Z$ is nonempty, and that $Z$ is exactly the set of the species $i$ with $c_i = 0$ for all $c \in F_Z$. Then $F_Z$ contains a steady state of the system in its relative interior if and only if $Z$ is a [siphon](siphon-prime-decomposition/is-siphon.md), that is, every reaction whose product complex contains a species of $Z$ has a reactant complex that contains a species of $Z$. The relative interior is the interior in the affine hull.

See [Boundary steady states lie on siphon faces](boundary-steady-states-lie-on-siphon-faces.md) for general mass-action systems.

## Remarks

- The conditions on $Z$ are needed. For $A \rightleftarrows B$ and $c^{(0)} = (1, 1)$, the set $F_\emptyset$ is the whole compatibility class and has a positive steady state in its relative interior, although a siphon is nonempty by definition; and $Z = \{A, B\}$ is a siphon with $F_Z = \emptyset$. For the third condition take $B \rightleftarrows A + 2B$ with both rate constants $1$, $c^{(0)} = (1, 1)$ and $Z = \{A\}$. Then $F_Z$ consists of the point $(0, 0)$ alone, which is a steady state, but $\{A\}$ is not a siphon; the species that vanish on $F_Z$ are $A$ and $B$.
- For a complex-balanced system and $c^{(0)}$ as above, the class $(c^{(0)} + H) \cap \mathbb{R}^S_{\ge 0}$ contains a steady state with a zero coordinate if and only if $F_Z \ne \emptyset$ for some siphon $Z$. The zero set of such a steady state is a siphon. Conversely, if $F_Z \ne \emptyset$ for a siphon $Z$, let $Z'$ be the set of the species that vanish on all of $F_Z$. Then $Z \subseteq Z'$ and $F_{Z'} = F_Z$. A reaction that produces a species of $Z'$ consumes one: otherwise it produces no species of $Z$, and a small step along its reaction vector from a point of $F_Z$ that is positive outside $Z'$ would stay in $F_Z$ and make a species of $Z'$ positive. So $Z'$ is a siphon, and the statement above applies to it.

These remarks are not part of the formal statement.

## Proof sketch

By the condition on $Z$, the relative interior of $F_Z$ consists of the points of $F_Z$ that are positive outside $Z$. A steady state there has the zero set $Z$, so $Z$ is a siphon. Conversely, let $Z$ be a siphon. A complex-balanced network is weakly reversible, so in each connected component of its graph of complexes either every complex contains a species of $Z$ or none does. The reactions between complexes without a species of $Z$ form a network on the species outside $Z$ that is complex balanced at the restriction of $c^*$. By the [Horn–Jackson theorem](../../../reaction-network-structure/complex-balancing-and-the-deficiency-zero-theore/exists-unique-equilibrium-of-is-complex.md), it has a positive equilibrium in the compatibility class of any point of the relative interior of $F_Z$. Extended by zero, this equilibrium lies in the relative interior of $F_Z$, and all other reactions have rate zero there.

## Sources

- Anne Shiu and Bernd Sturmfels, "Siphons in Chemical Reaction Networks", *Bulletin of Mathematical Biology* 72 (2010), 1448–1463, <https://doi.org/10.1007/s11538-010-9502-y>. Preprint version: arXiv:0904.4529 (2009), Section 2, Lemma 2.4, for the faces without the conditions on $Z$.
