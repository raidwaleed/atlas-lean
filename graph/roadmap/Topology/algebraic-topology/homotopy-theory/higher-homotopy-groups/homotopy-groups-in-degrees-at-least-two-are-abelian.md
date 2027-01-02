# The homotopy groups of a pointed space in degrees at least two are abelian

Let $X$ be a topological space, $x_0 \in X$ and $n \ge 2$ an integer. Then the [homotopy group](homotopy-group.md) $\pi_n(X, x_0)$ is abelian: for all continuous maps $f, g\colon [0,1]^n \to X$ that send the boundary of the cube to $x_0$,

$$[f] + [g] = [g] + [f],$$

where the sum is given by concatenation in the first coordinate.

## Expansion

Concatenation in the second coordinate also gives an operation on the set $\pi_n(X, x_0)$. The class of the constant map is a unit for both operations. Dividing the square of the first two coordinates into four quarters shows that each operation is compatible with the other. Two operations with a common unit and this property are equal and commutative. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Hatcher's book for the commutativity of the higher homotopy groups, compare the statement with it and give the place.

## Depends on

- [Homotopy group π_n(X, x_0), n ≥ 1: the homotopy classes of maps (I^n, ∂I^n) → (X, x_0), with the sum given by concatenation in the first coordinate](homotopy-group.md)

## Proof depends on

- [Group law on cubical homotopy classes](homotopy-group-group-structure.md), for the unit of the concatenation in each coordinate

## Sources

- Allen Hatcher, *Algebraic Topology*, Cambridge University Press, 2002 (not read; unverified).
